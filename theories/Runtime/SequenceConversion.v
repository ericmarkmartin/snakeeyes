From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictStorage ContainerAllocation ContainerPlan PlannedShapes
  DictFactory ProjectedList DictProjection.
From SnakeEyes.Runtime Require Import SequenceSnapshot.

(* Retain the dictionary and mapping routes. Both generic sequence
   operations can invoke an iterator on an unrecognized receiver. *)
Section Model.
  Context `{Countable Id}.
  Variable p : arena Id.
  Variable methods : method Id.
  Variable invoke : iterator Id.
  Local Notation state := (dictionary_world Id).
  Local Notation info := (layout p).
  Local Notation base := (DictProjection.model info methods).
  Local Notation exact := (exact_array_at info).
  Local Notation run := (perform p invoke).
  Implicit Types (x y : Id) (w next : state) (c : conversion).

  Definition model : collection_model state Id Id := {|
    arrays := arrays base;
    entries := entries base;
    exact_dict := exact_dict base;
    exact_array := exact_array base;
    materialize path x w observed r next :=
      match path with
      | CopyList => observed = w /\ run (copy p w x) x w r next
      | IterateList => observed = w /\ run (make_list p w x) x w r next
      | IterateTuple => observed = w /\ invoke TuplePayload x w r next
      | _ => materialize base path x w observed r next
      end;
    new_dict := new_dict base;
    detach := detach base;
    drop_entries := drop_entries base;
    build_set := build_set base;
    set_elements := set_elements base
  |}.

  Lemma copy_call x w out next :
    collect_call model ListTuple x w out next <-> run (copy p w x) x w out next.
  Proof.
    split; first by intros (observed & [_ Hstep] & _).
    intros Hstep. exists w. split; first done. destruct out; last done.
    exact (copy_shape _ _ _ _ _ _ Hstep).
  Qed.

  Lemma list_call x w out next :
    collect_call model SequenceList x w out next <-> run (make_list p w x) x w out next.
  Proof.
    split; first by intros (observed & [_ Hstep] & _).
    intros Hstep. exists w. split; first done. destruct out; last done.
    exact (list_shape _ _ _ _ _ _ Hstep).
  Qed.

  Lemma convert c x w out next :
    collect_call model (operation c) x w out next <-> execute p invoke c x w out next.
  Proof.
    destruct c; [apply copy_call| |apply list_call].
    rewrite /operation /execute /select /collect_call /select_route.
    change (exact_array model TuplePayload w x) with (exact TuplePayload w x).
    change (exact_array model ListPayload w x) with (exact ListPayload w x).
    destruct (exact TuplePayload w x); first done.
    destruct (exact ListPayload w x); first exact (copy_call x w out next).
    split; [by intros (seen & [_ Hiter] & Hshape)|].
    intros [Hiter Hshape]. by exists w.
  Qed.

  Lemma reduce c x w s out next :
    select p c w x = s -> effect_at (run s x) w out next ->
    effect_at (collect_call model (operation c) x) w out next.
  Proof.
    intros Hroute Hstep r last. by rewrite convert /execute Hroute Hstep.
  Qed.

  Lemma share_at c w x y :
    select p c w x = Share y ->
    effect_at (collect_call model (operation c) x) w (Returned y) w.
  Proof. intros Hroute. apply (reduce c x w _ _ _ Hroute). by intros. Qed.

  Lemma allocated_at c w x job :
    select p c w x = Construct job ->
    effect_at (collect_call model (operation c) x) w
      (answer (proposal job) (memory_error (factory info)) w x)
      (after (proposal job) w x).
  Proof. intros Hroute. apply (reduce c x w _ _ _ Hroute). apply allocation_at. Qed.

  Lemma iterator_at c w x kind out next :
    select p c w x = Iterate kind ->
    effect_at (invoke kind x) w out next ->
    (∀ y, out = Returned y -> exact kind next y = true) ->
    effect_at (collect_call model (operation c) x) w out next.
  Proof.
    intros Hroute Hstep Hshape. apply (reduce c x w _ _ _ Hroute).
    intros r last. split.
    - intros [Hiter _]. by apply Hstep.
    - intros [-> ->]. split; [by apply Hstep|]. destruct out; [by apply Hshape|done].
  Qed.
End Model.


(* A callback specialization for a known, finite, side-effect-free
   iterator. Its yielded values can differ from any stored elements. *)
Section Finite.
  Context `{Countable Id}.
  Variable p : arena Id.
  Variable emit : Id -> list Id.
  Local Notation failed := (memory_error (factory (layout p))).

  Definition batch kind (_ : dictionary_world Id) x := Some (blueprint p kind (emit x)).
  Definition finite : iterator Id :=
    λ kind, allocate (batch kind) failed.

  Lemma finite_result kind x w r next :
    finite kind x w r next -> callback p finite kind x w r next.
  Proof.
    intros Hstep. split; first done. destruct r as [y|]; last done.
    exact (proj1 (proj2 (fresh_exact p finite kind (emit x) w x y next Hstep))).
  Qed.

  Lemma finite_at methods c w x kind :
    select p c w x = Iterate kind ->
    effect_at (collect_call (model p methods finite) (operation c) x) w
      (answer (batch kind) failed w x) (after (batch kind) w x).
  Proof.
    intros Hiter. apply (reduce p methods finite c x w _ _ _ Hiter).
    intros r last. split; [by intros [Hcall _]|].
    by intros Hcall; apply finite_result.
  Qed.
End Finite.
