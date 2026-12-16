From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Tracing CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Analysis PairBootstrap PairExamples
  Decision DecisionObject ReturnObject TruthSequence TruthFallback TruthExamples Select FrameLink FixedFrame
  MeasureCaller MeasureReport MeasureTransfer MeasureSafety MeasureExamples.

(* The checker receives no count for the first list. On an ordinary
   return, either the stored count was positive or the other list
   was selected, which has one entry. Failure remains possible in
   the summary because the unknown count can exceed the limit. *)
Definition unknown_left := Facts None (Some StoredLength).
Definition stable_check how alias m info :=
  infer_measured_selection TrackUpdates 100%Z m 3 (right_summary true alias)
    ListPayload how (right_id alias) info.

Example positive_disjunction :
  stable_check OrElse false None unknown_left = Some (Report (Some (Interval 1 100)) true) ∧
  stable_check AndThen false None unknown_left = Some (Report (Some (Interval 0 1)) true).
Proof. done. Qed.

Example no_unjustified_lower_bound :
  stable_check OrElse true None unknown_left = Some (Report (Some (Interval 0 100)) true) ∧
  stable_check OrElse false None (Facts None None) =
    Some (Report (Some (Interval 0 100)) true) ∧
  stable_check OrElse false (Some (BooleanMethod Keep (Some true))) unknown_left =
    Some (Report (Some (Interval 0 100)) true).
Proof. done. Qed.

Example unknown_alternative :
  infer_measured_selection TrackUpdates 100%Z None 3 None ListPayload OrElse 4 unknown_left =
    Some (Report (Some (Interval 0 100)) true) ∧
  infer_measured_selection TrackUpdates 100%Z None 3 None ListPayload OrElse 4 left_summary =
    Some (single_value 2%Z).
Proof. done. Qed.

Theorem measured_positive_safe :
  adequate (Λ := decision_machine (return_model example_model)
      (result_query (question 100%Z 5 ∅)))
    NotStuck (enter [7;3] [] (short_circuit OrElse tt)) ((two_operands true,None),None)
    (measured_exit ∅ 100%Z 5 3 7 (two_operands true) ∅ OrElse
      (Report (Some (Interval 1 100)) true)).
Proof.
  apply (infer_measure_safe ∅ TrackUpdates 100%Z 5 3 7 (two_operands true)
    ∅ receiver_header ListPayload receiver_items (right_summary true false) OrElse unknown_left).
  - by apply check_closed_exact.
  - by apply (pair_consistent (two_lists true 4) receivers (pair_headers true)
      pair_kinds (pair_rows 4)).
  - intros z Hz. multiset_solver.
  - by apply check_live_exact.
  - by apply check_live_exact.
  - done.
  - done.
  - done.
  - intros _. by exists (pair_headers true).2, ListPayload, [4].
  - exact (proj1 positive_disjunction).
Qed.

(* An alias on the false path and a boolean method on the true path
   can both select the empty first operand. *)
Local Notation empty := (clear_payload (two_operands true) 3 receiver_header).
Local Notation choice m y := (selected_run example_model (question 100%Z 5 (bool_class m))
  [y;3] (short_circuit OrElse tt) empty 3 (Returned 3) empty).

Example zero_is_reachable :
  choice None 3 ∧ choice (Some (BooleanMethod Keep (Some true))) 7 ∧
  fixed_frame example_model (start_caller (Returned 3) measure_output) (empty,None) 1
    (Returned 0%Z) (empty,None).
Proof.
  split.
  - apply short_circuit_exact. exists (Returned false). split; last done.
    apply (fallback_selected 100%Z 5 ∅ 3 empty _ _ (no_boolean empty 3)). done.
  - split.
    + apply short_circuit_exact. exists (Returned true). split; last done.
      apply (boolean_selected 100%Z 5 (bool_class (Some (BooleanMethod Keep (Some true))))
        3 empty (BooleanMethod Keep (Some true)) _ _ eq_refl).
      by exists (Returned tt).
    + exact (measure_trace 100%Z 5 empty (Returned 3)).
Qed.
