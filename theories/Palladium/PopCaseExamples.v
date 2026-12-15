From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Named Examples FrameLink FrameSafety
  FrameExamples NamedFrames ListEdits ListPop PopExamples RelativeIndex RelativePop RelativeExamples
  MeasuredUpdate PopTrace PopBootstrap PopObserved PopSafety PopCallerExamples
  CaseAnalysis PopCases PopCaseSafety PopCaseExecution.

Local Open Scope string_scope.

Local Notation stored := (two_classes StoredLength StoredLength).
Local Notation report methods y fail last n :=
  (pop_report 3 y 100%Z 5 receiver_header nested_header [4] methods fail (rows_before last) n).

Example measure_self :
  report stored 7 true 3 (-1)%Z =
    Some [(Returned 2%Z,rows_after);(Raised 5,rows_before 3)].
Proof. done. Qed.

Example measure_distinct :
  report stored 7 true 7 (-1)%Z =
    Some [(Returned 1%Z,rows_after);(Raised 5,rows_before 7)].
Proof. done. Qed.

Example alias_ignores_spare_target :
  report stored 3 false 3 (-1)%Z = Some [(Returned 2%Z,rows_after)].
Proof. done. Qed.

Example miss_needs_no_returned_identity :
  report ∅ 7 true 4 (-4)%Z = Some [(Raised 5,rows_before 4)].
Proof. done. Qed.

Example decline_unknown_list :
  report stored 7 true 4 (-1)%Z = None.
Proof. done. Qed.

Example distinct_states_same_exception :
  report ∅ 3 true 3 (-1)%Z = Some [(Raised 5,rows_after);(Raised 5,rows_before 3)].
Proof. done. Qed.

Definition unchanged_on_error (r : outcome nat) (rows : list nat) :=
  match r with
  | Returned n => bool_decide (n = 2%Z ∧ rows = rows_after)
  | Raised e => bool_decide (e = 5 ∧ rows = rows_before 3)
  end.

Example reject_unconditional_rollback :
  check_cases unchanged_on_error (report ∅ 3 true 3 (-1)%Z) = false.
Proof. done. Qed.

(* One named caller, either a committed self-measurement or rollback.
   The executable proof obligation includes both the result and the heap. *)
Theorem checked_self_pop :
  adequate (Λ := named_linked_machine (Name := string) (relative_model 100%Z 5 true))
    NotStuck last_length (inl ((initial_nested stored 3,None),None))
    (caller_exit objects (λ out σ, ∃ rows, unchanged_on_error out rows = true ∧
      measured_rows 3 3 receiver_header nested_header [4] σ.1 rows)).
Proof.
  eapply lift_frames with (c := relative_pop (-1)) (k := ReturnLength 0); [done|done|].
  apply (check_pop_sound (nested_heap 3) stored 3 3 receiver_header nested_header
    (rows_before 3) [4] 100%Z 5 true (-1) frame_exampleΣ).
  - by apply check_closed_exact.
  - done.
  - done.
  - by apply check_live_exact.
  - done.
Qed.

(* Rejection is justified by an execution. The exception can be raised
   after removing the list's own edge. *)
Example committed_counterexample :
  ∃ count after, measurement_run (relative_model 100%Z 5 true) (-1)%Z (-1)%Z 3
    (initial_nested ∅ 3) count (Raised 5) after ∧
    measured_rows 3 3 receiver_header nested_header [4] after rows_after.
Proof.
  eapply pop_report_realized; [|exact distinct_states_same_exception|].
  - split; last done. split; first apply outer_start. done.
  - by apply elem_of_cons; left.
Qed.
