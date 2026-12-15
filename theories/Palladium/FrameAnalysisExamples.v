From Stdlib Require Import String ZArith Lia.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Initialization Measurements Examples Named
  Lowering NamedExamples ReturnObject ReturnSequences ReturnExamples FrameLink FrameBounds FrameSafety
  FrameExamples NamedFrames FrameNameExamples
  Analysis InferAdequacy FrameAnalysis FrameAnalysisSafety.
From SnakeEyes.Runtime Require Import CheckGraph.

Local Open Scope string_scope.

Definition frame_report mode items :=
  analyze_named_frames mode 100%Z ListPayload "list" "x" (starting_facts items)
    (Some (alias_bits 3 items)).

Definition frame_claim mode items :=
  check_frames mode 100%Z ListPayload "list" "x" (starting_facts items)
    (Some (alias_bits 3 items)).

Definition inferred_frames h items body next φ :=
  adequate (Λ := named_linked_machine (Name := string) example_model) NotStuck
    (apply_named [("list",3)] body "x" next)
    (inl ((sequence_start h 3 receiver_header ListPayload items,None),None))
    (caller_exit objects (λ out _, φ out)).

Definition named_length : named string hook := NReturnLength "x".

Example read_self_then_length :
  frame_report TrackUpdates [3] (named_take 0) named_length = Some (single_value 0%Z) ∧
  frame_report TrackUpdates [3] (named_take 0) append_in_caller = Some (single_value 1%Z).
Proof. done. Qed.

(* An old length of one, an unknown alias, and a known distinct
   detached item cannot certify the same post-call length. *)
Example rejects_stale_and_unrelated_lengths :
  frame_claim TrackUpdates [3] (named_take 0) named_length 1%Z = false ∧
  frame_claim ForgetWrites [3] (named_take 0) named_length 0%Z = false ∧
  frame_claim TrackUpdates receiver_items (named_take 0) named_length 0%Z = false.
Proof. done. Qed.

Example inspect_without_payload :
  frame_report TrackUpdates receiver_items (named_take 0) named_inspect =
    Some (single_value 1%Z) ∧
  frame_report TrackUpdates receiver_items (named_take 0) named_length =
    Some (Report (Some (Interval 0 100)) true) ∧
  frame_report TrackUpdates receiver_items (named_take 2) named_length = Some only_error.
Proof. done. Qed.

Example checked_self_round_trip :
  inferred_frames self_heap [3] (named_take 0) append_in_caller (λ out, out = Returned 1%Z).
Proof.
  apply (check_frames_sound TrackUpdates 100%Z 5 self_heap 3 receiver_header ListPayload
    [3] "list" "x"); [apply check_closed_exact| |apply check_live_exact|]; done.
Qed.

Example checked_detached_inspection :
  inferred_frames (starting_heap ListPayload) receiver_items (named_take 0) named_inspect
    (λ out, out = Returned 1%Z).
Proof.
  apply (check_frames_sound TrackUpdates 100%Z 5 (starting_heap ListPayload) 3 receiver_header
    ListPayload receiver_items "list" "x"); [apply check_closed_exact| |apply check_live_exact|]; done.
Qed.

(* An append creates a new, known self-reference. Using the item
   from index 2 to replace the effective slot is justified only after
   that update has been tracked. *)
Definition append_and_override f : named string (result_call hook) :=
  NCopy "alias" "list" (NCall (Invoke f) "alias" (NBindItem "loaded" "list" 2
    (NCall (Invoke (Install (Override 7))) "loaded" (NReturnObject "list")))).

Example created_alias_overrides_slot :
  frame_report TrackUpdates receiver_items (append_and_override AppendSelf) named_length =
    Some (single_value 7%Z) ∧
  frame_report ForgetWrites receiver_items (append_and_override AppendSelf) named_length = None.
Proof. done. Qed.

Example checked_created_alias :
  inferred_frames (starting_heap ListPayload) receiver_items (append_and_override AppendSelf)
    named_length (λ out, out = Returned 7%Z).
Proof.
  apply (check_frames_sound TrackUpdates 100%Z 5 (starting_heap ListPayload) 3 receiver_header
    ListPayload receiver_items "list" "x"); [apply check_closed_exact| |apply check_live_exact|]; done.
Qed.

Example possible_failure_crosses_boundary :
  frame_report TrackUpdates receiver_items (append_and_override TryAppendSelf) named_length =
    Some (Report (Some (singleton_range 7)) true) ∧
  frame_claim TrackUpdates receiver_items (append_and_override TryAppendSelf) named_length 7%Z = false.
Proof. done. Qed.

Example checked_possible_failure :
  inferred_frames (starting_heap ListPayload) receiver_items (append_and_override TryAppendSelf)
    named_length (λ out, out = Returned 7%Z ∨ out = Raised 5).
Proof.
  eapply (frames_report_sound TrackUpdates 100%Z 5 (starting_heap ListPayload) 3
    receiver_header ListPayload receiver_items "list" "x") with
      (rows := Some (alias_bits 3 receiver_items))
      (r := Report (Some (singleton_range 7)) true);
    [apply check_closed_exact; done|done|apply check_live_exact; done|apply FrameFacts.exact_marks|done|].
  intros [z|e] Hout.
  - left. f_equal. change (7 <= z <= 7)%Z in Hout. lia.
  - destruct Hout as [_ ->]. by right.
Qed.

Example missing_marks_allow_error :
  analyze_named_frames TrackUpdates 100%Z ListPayload "list" "x" (starting_facts [3])
    None (named_take 0) named_inspect = Some (Report (Some (singleton_range 1)) true).
Proof. done. Qed.

Example reject_bad_channel :
  frame_report TrackUpdates receiver_items
    (NCall PublishResult "list" (NReturnConstant 1)) named_length = None ∧
  frame_report TrackUpdates receiver_items (NReturnConstant 0) named_length = None.
Proof. done. Qed.
