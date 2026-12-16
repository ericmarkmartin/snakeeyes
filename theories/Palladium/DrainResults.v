From Stdlib Require Import ZArith Lia ssreflect.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Select Decision DecisionTrace
  TruthRun TruthPriority MeasuredUpdate DrainProfile.

Definition guarded_scalar {Id} (r : api_result bool Id) : outcome Id :=
  match r with Returned _ => Returned 0%Z | Raised e => Raised e end.

Section Results.
  Context `{Countable Id} {Slot F : Type}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Variable w : sequence_state Id.
  Variable items : list Id.
  Local Notation current := (drain_count (maximum m) fault items).
  Local Notation empty := (clear_payload w x hd).

  Definition tested_count := length_truth current.
  Definition tested_world := drain_after x hd w current.
  Definition picked_operand how y := operand_result how x y tested_count.
  Definition measured_operand y : outcome Id :=
    if decide (y = x) then Returned 0%Z else Raised fault.
  Definition picked_measure (r : api_result Id Id) : outcome Id :=
    match r with Returned y => measured_operand y | Raised e => Raised e end.

  Lemma clear_twice : clear_payload empty x hd = empty.
  Proof. by rewrite /clear_payload /put_payload /= insert_insert_eq insert_insert_eq. Qed.

  Lemma test_succeeded b :
    tested_count = Returned b -> tested_world = empty.
  Proof. unfold tested_count, tested_world. by destruct current. Qed.

  Lemma test_failed e :
    tested_count = Raised e -> e = fault ∧ tested_world = w.
  Proof.
    unfold tested_count, tested_world, drain_count, checked_length.
    destruct (decide _); by inversion 1.
  Qed.

  Hypothesis bound : (0 <= maximum m)%Z.
  Hypothesis profile : reads_then_clears m fault x hd.
  Hypothesis ready : drain_input x hd w items.

  (* After a successful first call, the second call either enters
     the same method with an empty row or hits the missing slot.
     Both paths leave the post-test storage unchanged. *)
  Theorem remeasure y r after :
    size_action m y empty r after ->
    length_result r = measured_operand y ∧ after = empty.
  Proof.
    have Hempty := cleared_input x hd w items ready. rewrite /measured_operand.
    destruct (decide (y = x)) as [->|Hne].
    - rewrite (draining_size m fault x hd profile _ _ Hempty).
      intros [-> ->]. rewrite /drain_count /checked_length /=.
      destruct (decide _) as [Hfit|Hbad]; [by rewrite /drain_after clear_twice|lia].
    - rewrite (other_size m fault x hd profile _ _ Hempty _ _ _ Hne). by intros [-> ->].
  Qed.

  Lemma empty_call r after :
    measure_returned m x empty r after <-> r = Returned 0%Z ∧ after = empty.
  Proof.
    split.
    - intros (out & Hcall & ->). have Hout := remeasure _ _ _ Hcall.
      by rewrite /measured_operand decide_True in Hout.
    - intros [-> ->]. have Hempty := cleared_input x hd w items ready.
      exists (drain_count (maximum m) fault []). split.
      + apply (draining_size m fault x hd profile _ _ Hempty). split; first done.
        rewrite /drain_count /checked_length /=. destruct (decide _);
          [by rewrite /drain_after clear_twice|lia].
      + symmetry. by apply checked_value.
  Qed.

  Theorem guarded_drain_exact k r after :
    decision_run m (count_question m) (enter [x] [] guarded_length) (w,None)
      k r (after,pending_error r) <->
    k = truth_steps tested_count ∧ r = guarded_scalar tested_count ∧ after = tested_world.
  Proof.
    rewrite (guarded_length_run m (count_question m) x w).
    have Htest := draining_truth m fault x hd profile w items ready.
    have Hsuffix : guarded_exit m x tested_count tested_world k r after <->
        k = truth_steps tested_count ∧ r = guarded_scalar tested_count ∧ after = tested_world.
    { destruct tested_count as [[|]|e] eqn:Hout; try done.
      rewrite (test_succeeded true Hout) /guarded_exit empty_call. done. }
    rewrite -Hsuffix. split.
    - intros (out & mid & Hcall & Hrest). by apply Htest in Hcall as [-> ->].
    - intros Hrest. exists tested_count, tested_world. split; last done. by apply Htest.
  Qed.

  Theorem picked_exact how y k r after :
    selected_run m (count_question m) [y;x] (short_circuit how tt) w k r after <->
    k = select_steps tested_count ∧ r = picked_operand how y ∧ after = tested_world.
  Proof.
    rewrite short_circuit_exact. split.
    - intros (out & Hcall & -> & ->).
      by apply (draining_truth m fault x hd profile w items ready) in Hcall as [-> ->].
    - intros (-> & -> & ->). exists tested_count. split; last done.
      by apply (draining_truth m fault x hd profile w items ready).
  Qed.
End Results.
