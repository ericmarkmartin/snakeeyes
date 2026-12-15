From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Calls
  Protocol Iteration IteratorObjects IteratorDispatch ExceptionFilter Methods
  Search IterSearch MethodContains.

(* A descriptor on the class of object 2 returns callable 4. It
   produces answer 5, whose release appends key 6. The second C call
   gets a fresh iterator 7 over the resulting contents. *)
Inductive event :=
| Bind
| Invoke (func : nat) (args : list nat)
| DropTarget (func : nat)
| TestTruth (obj : nat)
| DropAnswer (obj : nat)
| Acquire (source : nat)
| Advance (cursor : nat)
| DropItem (item : nat)
| StopCleared
| DropCursor (cursor : nat).

Inductive failure := EndOfInput | BadRequest.
Record world := State {
  items : list nat;
  remaining : list nat;
  history : list event
}.

Definition start := State [] [] [].
Definition emit w e := State
  (match e with DropAnswer 5 => items w ++ [6] | _ => items w end)
  (match e with
   | Acquire 2 => items w
   | Advance 7 => tail (remaining w)
   | _ => remaining w
   end) (history w ++ [e]).

Definition ordinary := ObjectRecord 0 Ordinary ∅ [].
Definition objects : object_heap nat :=
  <[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]>
  (<[1 := Some (ObjectRecord 0 (ClassBases []) {[contains_name := 3]} [])]>
  (<[2 := Some (ObjectRecord 1 Ordinary ∅ [])]>
   (gset_to_gmap (Some ordinary) ({[3;4;5;6;7;8]} : gset nat)))).
Definition attrs : attribute_model world nat unit failure := {|
  graph := λ _, objects;
  ancestors := λ _ _, [];
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d x w out after,
    out = match d,x with 3,2 => Returned 4 | _,_ => Raised BadRequest end /\ after = emit w Bind;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.
Definition methods : method_model world nat unit failure := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ f args w out after,
    out = match f,args with 4,[6] => Returned 5 | _,_ => Raised BadRequest end /\
    after = emit w (Invoke f args);
  drop_target := λ t _ w after, after = emit w (DropTarget (method_function t))
|}.

Definition iterator_features : iterator_model world nat failure := {|
  features := λ _ x k, match k,x with NextSlot,7 => true | _,_ => false end;
  inspect := λ _ _, None;
  allocate := λ _ _ _ _, False;
  reject_source := λ _ _ _ _, False
|}.
Definition iterators : iteration_protocol world nat unit failure := {|
  iterator_objects := iterator_features;
  iteration_slot := λ kind _ x, match kind,x with Synchronous,2 => Some tt | _,_ => None end;
  call_iterator := λ _ _ x w out after, out = Returned 7 /\ after = emit w (Acquire x);
  iteration_failure := λ _ w e after, e = BadRequest /\ after = w;
  release_iterator := λ it _ w after, after = emit w (DropCursor it)
|}.

Definition bound := emit start Bind.
Definition invoked := emit bound (Invoke 4 [6]).
Definition unbound := emit invoked (DropTarget 4).
Definition tested := emit unbound (TestTruth 5).
Definition changed := emit tested (DropAnswer 5).
Definition opened := emit changed (Acquire 2).
Definition advanced := emit opened (Advance 7).
Definition dropped := emit advanced (DropItem 6).
Definition stopped := emit dropped (Advance 7).
Definition cleared := emit stopped StopCleared.
Definition finished := emit cleared (DropCursor 7).

Section Trace.
  Variable compare : comparison_model world nat failure.
  Variable limit : Z.

  Definition iteration : search_protocol world nat unit failure := {|
    search_iterators := iterators;
    advance_search := λ it w out after,
      out = match remaining w with x :: _ => Returned (Some x) | [] => Raised EndOfInput end /\
      after = emit w (Advance it);
    search_stop := λ e, match e with EndOfInput => true | _ => false end;
    clear_stop := λ _ w after, after = emit w StopCleared;
    search_comparison := compare;
    search_type_error := λ _, false;
    not_iterable := λ _ _ _ _ _, False;
    scan_error := λ _ w e after, e = BadRequest /\ after = w;
    release_item := λ item _ w after, after = emit w (DropItem item)
  |}.

  Definition profile : membership_protocol world nat nat unit failure := {|
    fallback_search := iterator_search iteration;
    membership_slot := λ _ x, match x with 2 => Some PythonContains | _ => None end;
    native_contains := λ _ _ _ _ _ _, False;
    none_singleton := 8;
    disabled_container := λ _ w e after, e = BadRequest /\ after = w;
    membership_truth := λ v w out after, out = Returned true /\ after = emit w (TestTruth v);
    release_answer := λ v _ w after, after = emit w (DropAnswer v)
  |}.

  Lemma release_adds_key :
    effect_at (python_contains limit methods profile 2 6) start (Returned true) changed.
  Proof.
    apply (member_answer limit methods profile 2 6 start 3 (Target 4 None) bound 5 invoked
      unbound _ tested); [done| |done|by intros|by intros|by intros|by intros].
    change (effect_at (chain (descriptor_value attrs 3 2) (λ f, succeed (Target f None)))
      start (Returned (Target 4 None)) bound).
    apply (chain_success_at _ _ 4 _ bound); by intros.
  Qed.

  Lemma acquire_after_release :
    effect_at (get_iterator iterators Synchronous 2) changed (Returned 7) opened.
  Proof.
    intros out after. rewrite get_iterator_exact.
    change (chain (call_iterator iterators Synchronous tt 2)
      (validate_iterator iterators Synchronous) changed out after <->
      out = Returned 7 /\ after = opened).
    have Hcall : effect_at (call_iterator iterators Synchronous tt 2)
      changed (Returned 7) opened by intros.
    by rewrite (chain_at _ _ _ _ _ Hcall).
  Qed.

  Lemma count_changed :
    (0 < limit)%Z -> identical compare 6 6 = true ->
    effect_at (count_if_present limit (membership_search limit methods profile) 2 6)
      start (Returned 1%Z) finished.
  Proof.
    intros Hlimit Hsame.
    apply (count_after_member _ _ _ _ _ _ changed); [done|apply release_adds_key|].
    apply (count_singleton iteration limit _ _ _ 7 opened advanced dropped cleared);
      [done|apply acquire_after_release| |done|by intros| |by intros].
    - have Hfirst : effect_at (advance_search iteration 7) opened (Returned (Some 6)) advanced
        by intros.
      intros out after. by rewrite /search_next (next_at _ _ _ _ _ _ _ _ _ Hfirst).
    - have Hstop : effect_at (advance_search iteration 7) dropped (Raised EndOfInput) stopped
        by intros.
      intros out after. by rewrite /search_next (next_at _ _ _ _ _ _ _ _ _ Hstop).
  Qed.
End Trace.
