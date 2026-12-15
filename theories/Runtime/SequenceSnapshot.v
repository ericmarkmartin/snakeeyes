From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictStorage ContainerAllocation ContainerPlan PlannedShapes
  DictFactory ProjectedList DictProjection.

(* The caller can distinguish identity reuse from allocation. In
   particular an empty list needs no fresh tuple when a canonical
   empty tuple is already present. *)
Record arena (Id : Type) := Arena {
  layout : pool Id;
  singleton : Id
}.
Arguments Arena {Id} _ _.
Arguments layout {Id} _.
Arguments singleton {Id} _.

Inductive choice (Id : Type) :=
| Share (obj : Id)
| Construct (job : option (plan Id))
| Iterate (kind : array_kind).
Arguments Share {Id} _.
Arguments Construct {Id} _.
Arguments Iterate {Id} _.

Inductive conversion := ListAsTuple | ToTuple | ToList.
Definition operation c :=
  match c with ListAsTuple => ListTuple | ToTuple => SequenceTuple | ToList => SequenceList end.

Section Routing.
  Context `{Countable Id}.
  Variable p : arena Id.
  Local Notation info := (layout p).
  Local Notation empty := (singleton p).
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Local Notation exact := (exact_array_at info).
  Implicit Types (x : Id) (w : state) (items : list Id) (kind : array_kind)
    (c : conversion) (s : choice Id).

  Definition address_for kind items :=
    match kind, items with
    | TuplePayload, [] => empty
    | _, _ => output info
    end.
  Definition class_for kind :=
    match kind with ListPayload => list_class info | TuplePayload => tuple_class info end.
  Definition blueprint kind items := Plan [] (Allocate (address_for kind items)
    (class_for kind) (Elements kind items)).
  Definition fresh kind items := Construct (Some (blueprint kind items)).
  Definition contents_at kind w x := storage_contents kind (sequence_part w) x.
  Definition reusable w :=
    exact TuplePayload w empty && bool_decide (contents_at TuplePayload w empty = Some []).
  Definition tuple w items :=
    match items with
    | [] => if reusable w then Share empty else fresh TuplePayload []
    | _ => fresh TuplePayload items
    end.
  Definition copy w x :=
    match contents_at ListPayload w x with
    | Some items => tuple w items
    | None => Construct None
    end.
  Definition fast_items w x :=
    if exact ListPayload w x then contents_at ListPayload w x
    else if exact TuplePayload w x then contents_at TuplePayload w x
    else if DictFactory.exact (factory info) w x then map fst <$> stored_entries w x
    else None.
  Definition make_list w x :=
    match fast_items w x with
    | Some items => fresh ListPayload items
    | None => Iterate ListPayload
    end.
  Definition select c w x :=
    match c with
    | ListAsTuple => copy w x
    | ToList => make_list w x
    | ToTuple => if exact TuplePayload w x then Share x
        else if exact ListPayload w x then copy w x else Iterate TuplePayload
    end.

  Lemma exact_live kind w x :
    consistent (sequence_part w) -> exact kind w x = true -> live (graph w) x.
  Proof.
    intros Hconsistent. rewrite /exact_array_at.
    destruct (payloads (sequence_part w) !! x) as [[h [k slots|k values]]|] eqn:Hrow;
      try discriminate. intros _. eexists. exact (Hconsistent _ _ _ Hrow).
  Qed.

  Lemma share_copy w x y :
    consistent (sequence_part w) -> copy w x = Share y ->
    y = empty /\ live (graph w) y /\ contents_at ListPayload w x = Some [].
  Proof.
    intros Hconsistent. rewrite /copy.
    destruct (contents_at ListPayload w x) as [[|item rest]|] eqn:Hitems; try discriminate.
    rewrite /tuple. destruct (reusable w) eqn:Hyes; last discriminate.
    intros [= <-]. split; first done. split; last done.
    apply (exact_live TuplePayload w _ Hconsistent).
    by apply andb_true_iff in Hyes as [Hyes _].
  Qed.

  Lemma share_live c w x y :
    consistent (sequence_part w) -> select c w x = Share y -> live (graph w) y.
  Proof.
    intros Hconsistent. destruct c; simpl.
    - intros Hcopy. exact (proj1 (proj2 (share_copy _ _ _ Hconsistent Hcopy))).
    - destruct (exact TuplePayload w x) eqn:Htuple.
      + intros [= <-]. exact (exact_live _ _ _ Hconsistent Htuple).
      + destruct (exact ListPayload w x); last discriminate.
        intros Hcopy. exact (proj1 (proj2 (share_copy _ _ _ Hconsistent Hcopy))).
    - rewrite /make_list. by destruct (fast_items w x).
  Qed.
End Routing.


Definition iterator (Id : Type) `{Countable Id} :=
  array_kind -> Id -> effect (dictionary_world Id) Id Id.

Section Steps.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable p : arena Id.
  Variable invoke : iterator Id.
  Local Notation info := (layout p).
  Local Notation failed := (memory_error (factory info)).
  Local Notation exact := (exact_array_at info).
  Implicit Types (x y : Id) (w next : state) (items : list Id) (kind : array_kind)
    (c : conversion) (s : choice Id) (job : option (plan Id)).

  Definition proposal job (_ : state) (_ : Id) := job.
  Definition callback kind x : effect state Id Id :=
    λ w r next, invoke kind x w r next /\
      match r with
      | Returned y => exact kind next y = true
      | Raised _ => True
      end.
  Definition perform s x : effect state Id Id :=
    match s with
    | Share y => λ w out next, out = Returned y /\ next = w
    | Construct job => allocate (proposal job) failed x
    | Iterate kind => callback kind x
    end.
  Definition execute c x : effect state Id Id :=
    λ w, perform (select p c w x) x w.

  Lemma installed_exact kind items w x next :
    perform (fresh p kind items) x w (Returned (address_for p kind items)) next ->
    exact kind next (address_for p kind items) = true /\
    contents_at kind next (address_for p kind items) = Some items.
  Proof.
    intros [Hout Hnext].
    rewrite /answer /selected /choose /proposal in Hout.
    destruct (prepare w (jobs (blueprint p kind items))) as [later|] eqn:Hready;
      last discriminate.
    rewrite /after /choose /proposal Hready in Hnext. simpl in Hnext. subst next.
    apply prepare_one in Hready as [_ ->]. split.
    - rewrite /exact_array_at /= lookup_insert_eq /=.
      by destruct kind; rewrite /= bool_decide_true.
    - apply list_or_tuple.
  Qed.

  Lemma fresh_exact kind items w x y next :
    perform (fresh p kind items) x w (Returned y) next ->
    y = address_for p kind items /\ exact kind next y = true /\
    contents_at kind next y = Some items.
  Proof.
    intros Hcall. have [Hout _] := Hcall.
    rewrite /answer /selected /choose /proposal in Hout.
    destruct (prepare w (jobs (blueprint p kind items))); last discriminate.
    injection Hout as ->. split; first done. exact (installed_exact _ _ _ _ _ Hcall).
  Qed.

  Lemma tuple_shape w items x y next :
    perform (tuple p w items) x w (Returned y) next ->
    exact TuplePayload next y = true /\ contents_at TuplePayload next y = Some items.
  Proof.
    destruct items as [|item rest]; last by intros Hcall; apply (proj2
      (fresh_exact TuplePayload (item :: rest) _ _ _ _ Hcall)).
    rewrite /tuple. destruct (reusable p w) eqn:Hreuse.
    - intros [[= ->] ->]. by rewrite /reusable andb_true_iff bool_decide_eq_true in Hreuse.
    - intros Hcall. exact (proj2 (fresh_exact _ _ _ _ _ _ Hcall)).
  Qed.

  Lemma copy_shape w x y next :
    perform (copy p w x) x w (Returned y) next ->
    ∃ items, contents_at ListPayload w x = Some items /\
      contents_at TuplePayload next y = Some items.
  Proof.
    rewrite /copy. destruct (contents_at ListPayload w x) as [items|]; last by intros [Hbad _].
    intros Hcall. exists items. split; first done.
    exact (proj2 (tuple_shape w items _ _ _ Hcall)).
  Qed.

  Lemma list_shape w x y next :
    perform (make_list p w x) x w (Returned y) next ->
    exact ListPayload next y = true.
  Proof.
    rewrite /make_list. destruct (fast_items p w x) as [items|].
    - intros Hcall. exact (proj1 (proj2 (fresh_exact _ _ _ _ _ _ Hcall))).
    - by intros [_ Hshape].
  Qed.
End Steps.
