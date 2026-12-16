From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Tracing CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Analysis PairBootstrap PairExamples
  Decision DecisionObject ReturnObject TruthSequence TruthExamples Select ProjectionCaller
  MeasureCaller MeasureReport MeasureTransfer MeasureSafety.

(* x and y start with two and one entries respectively. When both
   arguments are x the checker receives no separate row for y. *)
Definition two_operands shared :=
  pair_start (two_lists shared 4) receivers (pair_headers shared) pair_kinds (pair_rows 4).
Definition right_id (alias : bool) := if alias then 3 else 7.
Definition right_summary (shared alias : bool) :=
  if alias then None else Some (shared,Facts (Some 1) (Some StoredLength)).
Definition left_summary := Facts (Some 2) (Some StoredLength).
Definition receiver_test f := BooleanMethod f (Some false).

Definition measured_check mode shared alias m :=
  infer_measured_selection mode 100%Z (Some m) 3 (right_summary shared alias)
    ListPayload OrElse (right_id alias) left_summary.

Definition measured_pair shared alias m summary :=
  let tests := bool_class (Some m) in
  let w := two_operands shared in
  let y := right_id alias in
  adequate (Λ := decision_machine (return_model example_model)
      (result_query (question 100%Z 5 tests)))
    NotStuck (enter [y;3] [] (short_circuit OrElse tt)) ((w,None),None)
    (measured_exit ∅ 100%Z 5 3 y w tests OrElse summary).

Lemma check_measured_pair mode shared alias m summary :
  measured_check mode shared alias m = Some summary ->
  measured_pair shared alias m summary.
Proof.
  intros Hcheck.
  apply (infer_measure_safe ∅ mode 100%Z 5 3 (right_id alias) (two_operands shared)
    (bool_class (Some m)) receiver_header ListPayload receiver_items
    (right_summary shared alias) OrElse left_summary).
  - apply check_closed_exact. by destruct shared.
  - apply (pair_consistent (two_lists shared 4) receivers (pair_headers shared)
      pair_kinds (pair_rows 4)); by destruct shared.
  - intros z Hz. multiset_solver.
  - apply check_live_exact. by destruct shared.
  - apply check_live_exact. by destruct shared, alias.
  - by destruct shared.
  - by destruct shared.
  - done.
  - destruct alias; first done. intros _.
    exists (pair_headers shared).2, ListPayload, [4]. destruct shared; repeat split; done.
  - exact Hcheck.
Qed.

(* The first operand returns false after installing a new length
   method. It can itself be collected before y uses that method. *)
Definition switch_length k := receiver_test (Install k).

Example same_class_changes_the_caller :
  measured_pair true false (switch_length (Override 7)) (single_value 7%Z) ∧
  measured_pair false false (switch_length (Override 7)) (single_value 1%Z).
Proof. split; by apply (check_measured_pair TrackUpdates). Qed.

Example payload_mutation_respects_identity :
  measured_pair true false (receiver_test ClearList) (single_value 1%Z) ∧
  measured_pair true true (receiver_test ClearList) (single_value 0%Z).
Proof. split; by apply (check_measured_pair TrackUpdates). Qed.

Example allocation_can_fail_before_selection :
  measured_pair true false (receiver_test TryAppendSelf) (add_error true (single_value 1%Z)) ∧
  measured_pair true true (receiver_test TryAppendSelf) (add_error true (single_value 3%Z)).
Proof. split; by apply (check_measured_pair TrackUpdates). Qed.

Example class_writes_require_slot_evidence :
  measured_check ForgetWrites true false (switch_length (Override 7)) =
    Some (Report (Some (Interval 0 100)) true) ∧
  measured_check ForgetWrites false false (switch_length (Override 7)) = Some (single_value 1%Z) ∧
  measured_check TrackUpdates false false (receiver_test Reconfigure) =
    Some (Report (Some (Interval 0 100)) true).
Proof. done. Qed.

(* The same scalar exception report can arise at different stages.
   A failed conversion of the boolean method's result prevents the
   caller from running. A raising length method runs one step later. *)
Example early_and_late_failure :
  measured_pair true false (BooleanMethod (Install StoredLength) None) only_error ∧
  measured_pair true false (switch_length RaisingLength) only_error ∧
  measured_pair false false (switch_length RaisingLength) (single_value 1%Z).
Proof. split; [|split]; by apply (check_measured_pair TrackUpdates). Qed.
