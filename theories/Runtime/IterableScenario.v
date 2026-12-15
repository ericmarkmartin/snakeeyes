From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Protocol Iteration IteratorObjects
  IteratorDispatch ExceptionFilter Indexed Collections ConsumeIterator ConsumeTrace IterableSet.
Import ListNotations.

(* A finite, deterministic callback script used to exercise both public
   constructors. Identities denote reserved objects in one fixed graph.
   Events are stored most recent first. *)
Inductive obj := Meta | Source | Iterator | Member | Rejected | Target
               | Stop | NoMemory | OpenError | ReadFailure | BadHash.

Global Instance obj_decision : EqDecision obj.
Proof. solve_decision. Defined.

Global Instance obj_countable : Countable obj.
Proof.
  refine (inj_countable' (λ x, match x with
    | Meta => 0 | Source => 1 | Iterator => 2 | Member => 3 | Rejected => 4 | Target => 5
    | Stop => 6 | NoMemory => 7 | OpenError => 8 | ReadFailure => 9 | BadHash => 10 end)
    (λ i, match i with
    | 0 => Meta | 1 => Source | 2 => Iterator | 3 => Member | 4 => Rejected | 5 => Target
    | 6 => Stop | 7 => NoMemory | 8 => OpenError | 9 => ReadFailure | _ => BadHash end) _).
  by intros [].
Defined.

Inductive phase := Exhausted | OpenFails | ReadFails | InsertFails | StopRaised | DirectEnd.
Inductive event :=
| Reserve (frozen : bool) | Exhaustion | Open | Yield (item : obj)
| AdvanceFailed | NaturalEnd | RaiseStop | ClearStop
| Hash (key : obj) | Release (item : obj) (indicator : option obj) | Track (frozen : bool).
Definition world := list event.
Definition response (A : Type) := (api_result A obj * world)%type.

Definition script {A B} (fn : A -> world -> response B) (arg : A) : effect world B obj :=
  λ w out after, out = (fn arg w).1 /\ after = (fn arg w).2.

Lemma script_at {A B} (fn : A -> world -> response B) arg w :
  effect_at (script fn arg) w (fn arg w).1 (fn arg w).2.
Proof. by intros out after. Qed.

Definition reserve p (frozen : bool) w : response obj :=
  match p with
  | Exhausted => (Raised NoMemory, Exhaustion :: w)
  | _ => (Returned Target, Reserve frozen :: w)
  end.

Definition open_source p x w : response obj :=
  match x, p with
  | Source, OpenFails => (Raised OpenError, Open :: w)
  | Source, _ => (Returned Iterator, Open :: w)
  | _, _ => (Raised OpenError, Open :: w)
  end.

Fixpoint first (w : world) :=
  match w with
  | [] | Reserve _ :: _ => true
  | Yield _ :: _ => false
  | _ :: rest => first rest
  end.

Definition raw p (_ : obj) w : response (option obj) :=
  if first w then (Returned (Some Member), Yield Member :: w) else
  match p with
  | ReadFails => (Raised ReadFailure, AdvanceFailed :: w)
  | InsertFails => (Returned (Some Rejected), Yield Rejected :: w)
  | StopRaised => (Raised Stop, RaiseStop :: w)
  | _ => (Returned None, NaturalEnd :: w)
  end.

Definition stop e := match e with Stop => true | _ => false end.
Definition clear (_ : obj) (w after : world) := after = ClearStop :: w.

Definition normalized p it w : response (option obj) :=
  match raw p it w with
  | (Raised Stop,mid) => (Returned None, ClearStop :: mid)
  | other => other
  end.

Definition insert (key : obj) w : response unit :=
  match key with
  | Rejected => (Raised BadHash, Hash key :: w)
  | _ => (Returned tt, Hash key :: w)
  end.

Definition release x err (w after : world) := after = Release x err :: w.
Definition publish frozen (_ : obj) (w after : world) := after = Track frozen :: w.

Definition has (_ : world) x slot :=
  match x,slot with Iterator,NextSlot => true | _,_ => false end.

Definition iterators : iterator_model world obj obj := {|
  features := has; inspect := λ _ _, None;
  IteratorObjects.allocate := λ _ _ _ _, False; reject_source := λ _ _ _ _, False
|}.

Definition opening p : iteration_protocol world obj unit obj := {|
  iterator_objects := iterators; iteration_slot := λ _ _ _, Some tt;
  call_iterator := λ _ _, script (open_source p);
  iteration_failure := λ _ _ _ _, False; release_iterator := release
|}.

Definition protocol p : consume_protocol world obj obj :=
  consume_iterator (opening p) (script (raw p)) stop clear (λ _, script insert).

Definition constructor p : iterable_model world obj obj :=
  IterableModel (protocol p) (script (reserve p))
    (λ _ x, match x with Target => true | _ => false end) publish.

Definition visible frozen (w : world) x :=
  match w,x with
  | Track mode :: _, Target => if Bool.eqb frozen mode then Some [Member] else None
  | _,_ => None
  end.

(* Other API operations stay outside this isolated profile. *)
Definition base : collection_model world obj obj := {|
  arrays := {| contents := λ _ _ _, None; index_failure := λ _ _ _ _, False;
               Indexed.release_item := λ _ _ _, False; commit_list := λ _ _ _ _, False |};
  entries := λ _ _, None; exact_dict := λ _ _, false; exact_array := λ _ _ _, false;
  materialize := λ _ _ _ _ _ _, False; new_dict := λ _ _ _, False; detach := λ _ _ _, False;
  drop_entries := λ _ _ _, False; build_set := λ _ _ _ _ _, False;
  set_elements := visible
|}.

Definition model p := iterable_factory (constructor p) base.

Lemma opens_at p x w :
  effect_at (open_stream (protocol p) x) w (open_source p x w).1 (open_source p x w).2.
Proof.
  intros out after. change
    (chain (script (open_source p) x) (validate_iterator (opening p) Synchronous)
       w out after /\
       match out with
       | Returned it => IterMethod tt <> NotIterable /\ has after it NextSlot = true
       | Raised _ => True end <-> out = (open_source p x w).1 /\ after = (open_source p x w).2).
  destruct (open_source p x w) as [[it|e] mid] eqn:Hopen.
  - have Hit : it = Iterator.
    { by destruct x,p; inversion Hopen. }
    subst it. have Hcall := script_at (open_source p) x w. rewrite Hopen in Hcall.
    rewrite (chain_at _ _ _ _ _ Hcall). split; first by intros [H _].
    intros [-> ->]. split; first done. split; [discriminate|done].
  - have Hcall := script_at (open_source p) x w. rewrite Hopen in Hcall.
    rewrite (chain_error_at _ _ _ _ _ Hcall). split; [by intros [H _]|by intros [-> ->]].
Qed.

Lemma next_at p it w :
  effect_at (next_item (protocol p) it) w (normalized p it w).1 (normalized p it w).2.
Proof.
  intros out after. change (next_item (protocol p)) with
    (iterator_next (script (raw p)) stop clear).
  rewrite (IteratorDispatch.next_at (script (raw p)) stop clear it w
    _ _ _ _ (script_at _ _ _)).
  unfold normalized. destruct (raw p it w) as [[value|e] mid]; first done. by destruct e.
Qed.
