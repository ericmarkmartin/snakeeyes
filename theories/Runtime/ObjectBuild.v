From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed Construction
  SequenceStorage TuplePack BuilderProfile Packing RepeatCall BuildValue.
Require SnakeEyes.Runtime.OnError.

Lemma deferred_release {W O E : Type} (objs : list O) (err : option E) (w after : W) :
  OnError.release_all no_change objs err w after <-> after = w.
Proof.
  revert w. induction objs as [|x xs IH]; intros w; first done.
  split.
  - intros (mid & -> & Heq). by apply IH.
  - intros Heq. exists w. split; first done. by apply IH.
Qed.

Section Profile.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : builder_profile Id.
  Variable empty none system : Id.
  Local Notation tuples := (storage_packing (builder_effects policy) empty).
  Local Notation fault := (build_fault policy AllocationFailed).
  Local Notation view := (arrays (builder_model policy)).
  Implicit Types (args : list (ownership * Id)) (w : sequence_world Id).

  (* The temporary disposal tuple is subject to the same size limit
     as the failed allocation. This is a deterministic profile. *)
  Definition emergency (n : nat) w (_ : Id) (err : option Id) (after : sequence_world Id) :=
    err = (if bool_decide (payload_limit policy TuplePayload < Z.of_nat n)%Z
           then Some fault else None) ∧ after = w.

  Definition model : build_model (sequence_world Id) Id Id :=
    BuildModel tuples none (λ w e after, e = system ∧ after = w) emergency no_change.

  Lemma dispose_exact objs e w after : dispose model objs e w after <-> after = w.
  Proof. apply deferred_release. Qed.

  Lemma scratch_failure args w e after :
    over_budget policy args.*2 = true ->
    ignore_arguments model args w fault e after <-> e = fault ∧ after = w.
  Proof.
    rewrite /over_budget length_fmap. intros Hlimit. split.
    - intros (err & mid & [-> ->] & Heq).
      rewrite Hlimit in Heq. by rewrite dispose_exact in Heq.
    - intros [-> ->]. exists (Some fault), w. split.
      + change (emergency (length args) w fault (Some fault) w).
        by rewrite /emergency Hlimit.
      + by rewrite dispose_exact.
  Qed.

  Definition prediction how args w :=
    match how, args with
    | Automatic, [] => (Returned none,w)
    | Automatic, [(_,x)] => (Returned x,w)
    | _, _ => predict policy empty args.*2 w
    end.

  Definition execution how args : effect (sequence_world Id) Id Id :=
    λ w out after, out = (prediction how args w).1 ∧ after = (prediction how args w).2.

  Lemma pack_refines args w out after :
    contents view TuplePayload w empty = Some [] ->
    is_class (sequence_heap w) (payload_class policy TuplePayload) ->
    items_live w args.*2 ->
    packing policy empty args.*2 w out after -> build_tuple model args w out after.
  Proof.
    intros Hemp Hclass Hitems Hrun.
    have Hpack := refines policy empty _ _ _ _ Hemp Hclass Hitems Hrun.
    destruct out as [x|e]; first done.
    have Hlimit : over_budget policy args.*2 = true ∧ e = fault.
    { destruct Hrun as [Ho _]. unfold predict in Ho.
      destruct args.*2 as [|x xs]; first done.
      destruct (over_budget policy (x :: xs)); last done. by injection Ho as ->. }
    destruct Hlimit as [Hlimit ->]. exists fault, after. split; first done.
    by apply scratch_failure.
  Qed.

  Theorem refines_build how args w out after :
    contents view TuplePayload w empty = Some [] ->
    is_class (sequence_heap w) (payload_class policy TuplePayload) ->
    items_live w args.*2 -> execution how args w out after ->
    build model how args w out after.
  Proof.
    destruct how; last by apply pack_refines.
    destruct args as [|[mode x] [|a args]]; try by intros _ _ _.
    apply pack_refines.
  Qed.
End Profile.
