From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples Named Analysis
  Identity PairAnalysis PairBootstrap PairExamples ListEdits EditBatch.

Local Open Scope string_scope.

Definition cross_append : named string paired_call :=
  NCall (EditList (AppendFrom Second)) "a" (NReturnLength "a").

Example append_other_returns_three : pair_safe true 4 cross_append 3%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

(* A local still owns its root after the edge it came from is
   overwritten and the source is emptied. The guard checks the first
   copy. Access through a different copy uses the same identity. *)
Definition use_after_clear : named string paired_call :=
  NBindItem "old" "a" 0 (NCopy "alias" "old"
    (NTryCall (RequireIdentity Second) "old"
      (NCall (EditList (ReplaceFrom 0 First)) "a"
        (NCall (ApplyHook ClearList) "a"
          (NCall (EditList (AppendFrom First)) "alias" (NReturnLength "b"))))
      "mismatch" (NReturnLength "a"))).

Example use_detached_alias : pair_safe true 7 use_after_clear 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example skip_on_mismatch : pair_safe true 4 use_after_clear 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example replace_requires_an_existing_cell :
  test_pair TrackUpdates true (NCall (EditList (ReplaceFrom (-1) Second)) "a"
    (NReturnLength "a")) = Some only_error ∧
  test_pair TrackUpdates false (NCall (EditList (ReplaceFrom 2 First)) "a"
    (NReturnLength "a")) = Some only_error ∧
  test_pair ForgetWrites true (NCall (EditList (AppendFrom Second)) "a"
    (NCall (EditList (ReplaceFrom 2 First)) "a"
      (NReturnLength "b"))) = Some (Report (Some (singleton_range 1)) true).
Proof. done. Qed.

Example edits_preserve_other_slots :
  test_pair TrackUpdates true (NCall (ApplyHook (Install (Override 7))) "b"
    (NCall (EditList (InsertFrom (-1) First)) "a"
      (NCall (EditList ReverseAll) "a" (NReturnLength "a")))) =
    Some (single_value 7%Z) ∧
  test_pair ForgetWrites false (NCall (EditList (InsertFrom 10 First)) "a"
    (NReturnLength "b")) = Some (single_value 1%Z).
Proof. done. Qed.

Local Notation model := (paired_model 100%Z 5 receivers).
Local Notation headers := (pair_headers true).
Local Notation start := (pair_start (two_lists true 7) receivers headers pair_kinds (pair_rows 7)).
Definition batch_safe ops expected rows :=
  adequate (Λ := palladium model) NotStuck (Running [3;7] (edit_program ops)) (start,None)
    (λ out σ, out = expected ∧ exit_valid objects out σ ∧ exact_rows receivers headers rows σ.1).

Lemma by_evaluation ops expected rows :
  run_edits 5 receivers ops (pair_rows 7) = (expected,rows) ->
  batch_safe ops expected rows.
Proof.
  intros Hrun. apply (edit_program_safe 100%Z 5 receivers headers ops (pair_rows 7)
    (two_lists true 7) (expected,rows)); [done| |done|done| |done].
  - by apply check_closed_exact.
  - by apply check_live_exact.
Qed.

(* The displaced and inserted item coincide in the first edit. The
   resulting rows have cross edges as well as self edges. *)
Example exact_edge_order :
  batch_safe [(First,ReplaceFrom 0 Second);(First,AppendFrom Second);
      (First,InsertFrom (-1) First);(First,ReverseAll);
      (Second,InsertFrom (-99) First);(Second,InsertFrom 99 Second)]
    (Returned 0%Z) ([7;3;4;7],[3;4;7]).
Proof. by apply by_evaluation. Qed.

Example failed_replacement_keeps_prefix :
  batch_safe [(Second,AppendFrom First);(First,ReplaceFrom 2 Second);(Second,ReverseAll)]
    (Raised 5) ([7;4],[4;3]).
Proof. by apply by_evaluation. Qed.
