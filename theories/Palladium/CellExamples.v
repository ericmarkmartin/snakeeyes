From Stdlib Require Import String ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import Language Sequences Named Analysis
  Identity PairAnalysis PairExamples ListEdits.

Local Open Scope string_scope.

(* No identity test is needed when the cell is known from a write. *)
Definition read_back : named string paired_call :=
  NCall (EditList (AppendFrom Second)) "a"
    (NBindItem "loaded" "a" 2
      (NCall (ApplyHook AppendSelf) "loaded" (NReturnLength "b"))).

Example write_establishes_identity : pair_safe true 4 read_back 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example forgetting_drops_written_identity :
  test_pair ForgetWrites true read_back = None.
Proof. done. Qed.

(* The first cell is unknown initially. After an insertion at the
   front it moves to index 1. A reverse of the three-item list keeps
   it at index 1. Reading it again recovers the guarded identity. *)
Definition moved_read : named string paired_call :=
  NBindItem "old" "a" 0
    (NTryCall (RequireIdentity Second) "old"
      (NCall (EditList (InsertFrom (-99) First)) "a"
        (NCall (EditList ReverseAll) "a"
          (NBindItem "moved" "a" 1
            (NCall (ApplyHook AppendSelf) "moved" (NReturnLength "b")))))
      "different" (NReturnLength "a")).

Example reread_after_reordering : pair_safe true 7 moved_read 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example skip_mutation_on_mismatch : pair_safe false 3 moved_read 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by left|done]. Qed.

(* In the mismatch branch the caught exception has been pushed onto
   the frame. The old read still points at an object distinct from b.
   Overwriting the other list cannot change that fact. *)
Definition negative_read : named string paired_call :=
  NBindItem "old" "a" 0
    (NTryCall (RequireIdentity Second) "old" (NReturnLength "a") "mismatch"
      (NCall (EditList (ReplaceFrom 0 First)) "b"
        (NBindItem "again" "a" 0
          (NTryCall (RequireIdentity Second) "again"
            (NReturnConstant 99) "still_different" (NReturnLength "a"))))).

Example retain_negative_identity_across_another_write :
  pair_safe true 4 negative_read 2%Z.
Proof. apply (from_pair_check ForgetWrites); [by right; left|done]. Qed.

(* The original local still denotes b. The current cell now denotes a.
   Both aliases are used after the replacement. *)
Definition overwritten_read name : named string paired_call :=
  NBindItem "old" "a" 0
    (NTryCall (RequireIdentity Second) "old"
      (NCall (EditList (ReplaceFrom 0 First)) "a"
        (NBindItem "new" "a" 0
          (NCall (ApplyHook AppendSelf) "old"
            (NCall (ApplyHook AppendSelf) "new"
              (NReturnLength name)))))
      "mismatch" (NCall (ApplyHook AppendSelf) "a"
        (NCall (ApplyHook AppendSelf) "b" (NReturnLength name)))).

Example old_and_new_are_distinct :
  pair_safe false 7 (overwritten_read "a") 3%Z ∧
  pair_safe false 7 (overwritten_read "b") 2%Z.
Proof. split; apply (from_pair_check TrackUpdates); [by right; right|done|by right; right|done]. Qed.

Example reject_stale_value :
  test_pair TrackUpdates false (overwritten_read "b") ≠ Some (single_value 3%Z) ∧
  test_pair ForgetWrites false (overwritten_read "b") = None.
Proof. done. Qed.

(* The count is the same after a reverse. A descriptor for the
   previous first cell cannot justify mutation through the new first
   cell. It would apply to index 1. *)
Definition reversed_read n : named string paired_call :=
  NBindItem "old" "a" 0
    (NTryCall (RequireIdentity Second) "old"
      (NCall (EditList ReverseAll) "a"
        (NBindItem "again" "a" n
          (NCall (ApplyHook AppendSelf) "again" (NReturnLength "b"))))
      "other" (NReturnLength "a")).

Example invalidation_is_position_sensitive :
  test_pair TrackUpdates true (reversed_read 0) = None ∧
  test_pair TrackUpdates true (reversed_read 1) = Some (single_value 2%Z).
Proof. done. Qed.
