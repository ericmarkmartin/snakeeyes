From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples Named Analysis
  Identity PairAnalysis PairBootstrap PairExamples ListEdits ListTransfer.

Local Open Scope string_scope.

(* A self-extension copies the old row. The callback observes four
   elements, and the second copy of the old first cell shares its
   identity. *)
Definition extend_self : named string paired_call :=
  NCall (TransferList (ExtendFrom First)) "a" (NReturnLength "a").

Example double_once : pair_safe true 3 extend_self 4%Z.
Proof. apply (from_pair_check TrackUpdates); [by left|done]. Qed.

Definition use_second_copy : named string paired_call :=
  NBindItem "old" "a" 0
    (NTryCall (RequireIdentity Second) "old"
      (NCall (TransferList (ExtendFrom First)) "a"
        (NBindItem "copy" "a" 2
          (NCall (ApplyHook AppendSelf) "copy" (NReturnLength "b"))))
      "mismatch" (NReturnLength "a")).

Example alias_follows_self_copy : pair_safe true 7 use_second_copy 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Definition shifted_suffix : named string paired_call :=
  NCall (EditList (AppendFrom Second)) "a"
    (NCall (TransferList (AssignSlice (-99) 2 None)) "a"
      (NBindItem "remaining" "a" 0
        (NCall (ApplyHook AppendSelf) "remaining" (NReturnLength "b")))).

Example suffix_moves_to_front : pair_safe true 4 shifted_suffix 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

(* b holds a. Copy its contents into a, then remove all edges from b.
   The independently stored alias in a still supports a write. *)
Definition use_replacement : named string paired_call :=
  NCall (EditList (ReplaceFrom 0 First)) "b"
    (NCall (TransferList (AssignSlice 0 1 (Some Second))) "a"
      (NCall (ApplyHook ClearList) "b"
        (NBindItem "new" "a" 0
          (NCall (ApplyHook AppendSelf) "new" (NReturnLength "a"))))).

Example retained_replacement : pair_safe false 7 use_replacement 3%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example clipped_slice_cases :
  test_pair TrackUpdates true (NCall (TransferList (AssignSlice 1 0 (Some Second))) "a"
    (NReturnLength "a")) = Some (single_value 3%Z) ∧
  test_pair TrackUpdates true (NCall (TransferList (AssignSlice (-7) 99 (Some First))) "a"
    (NReturnLength "a")) = Some (single_value 2%Z) ∧
  test_pair TrackUpdates true (NCall (TransferList (AssignSlice 0 99 None)) "a"
    (NReturnLength "a")) = Some (single_value 0%Z).
Proof. done. Qed.

Definition mixed_kinds := (ListPayload,TuplePayload).
Definition mixed_rows := ([4;4],[3;4]).
Local Notation headers := (pair_headers false).
Local Notation profile := (profile_of headers mixed_kinds).
Definition list_and_tuple : object_heap nat :=
  <[7 := Some (sequence_record headers.2 (Published TuplePayload [3;4]))]>
    (starting_heap ListPayload).
Local Notation model := (paired_model 100%Z 5 receivers).
Local Notation start := (pair_start list_and_tuple receivers headers mixed_kinds mixed_rows).

Definition extend_tuple name : named string paired_call :=
  NTryCall (TransferList (ExtendFrom Second)) "a"
    (NReturnLength name) "failed" (NReturnConstant 99).

Definition mixed_safe body z :=
  adequate (Λ := named_machine (Name := string) model) NotStuck
    (NamedFrame [("a",3);("b",7)] [] body) (start,None)
    (λ out σ, out = Returned z ∧ exit_valid objects out σ).

Lemma checked_mixed mode body z :
  check_pair mode 100%Z profile "a" "b" (starting_pair mixed_rows) body z = true ->
  mixed_safe body z.
Proof.
  intros Hcheck. apply (check_pair_sound mode 100%Z 5 list_and_tuple receivers headers
    mixed_kinds mixed_rows "a" "b"); [done| |done|done| |done].
  - by apply check_closed_exact.
  - by apply check_live_exact.
Qed.

Example tuple_is_a_source :
  mixed_safe (extend_tuple "a") 4%Z ∧ mixed_safe (extend_tuple "b") 2%Z.
Proof.
  split; [by apply (checked_mixed TrackUpdates)|by apply (checked_mixed ForgetWrites)].
Qed.

Example tuple_is_immutable :
  analyze_named_pair TrackUpdates 100%Z profile "a" "b" (starting_pair mixed_rows)
    (NCall (TransferList (ExtendFrom First)) "b" (NReturnLength "b")) = None.
Proof. done. Qed.
