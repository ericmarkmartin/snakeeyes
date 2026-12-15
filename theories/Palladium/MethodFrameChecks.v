From Stdlib Require Import String ZArith Lia.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named Analysis InferAdequacy
  ReturnObject NamedFrames FrameSafety FrameAnalysis MethodItem MethodEffect
  DynamicMethods MethodFrames.

Local Open Scope string_scope.
Definition item_table f : method_table := [(Override 7,(f,7%Z))].
Local Notation rows := (Some (alias_bits 3 receiver_items)).
Local Notation info := (starting_facts receiver_items).
Local Notation inspect f :=
  (inspect_method_frames TrackUpdates 100%Z ListPayload (item_table f) "x" "result" info rows).

Definition linked_method_safe f body caller r :=
  adequate (Λ := named_linked_machine (Name := string)
    (effectful_methods example_model 5 (table_lookup (item_table f)))) NotStuck
    (apply_named [("x",3)] body "result" caller) (inl ((initial_state ListPayload,None),None))
    (caller_exit objects (λ out _, admits 5 r out)).

Lemma derive_linked_method f body caller r :
  inspect f body caller = Some r -> linked_method_safe f body caller r.
Proof.
  apply (inspect_method_frames_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x" "result" (item_table f));
    [by apply check_closed_exact|done|by apply check_live_exact].
Qed.

Definition stored_size : named string hook :=
  NCall (Install StoredLength) "result" (NReturnLength "result").
Definition measure_again : named string hook :=
  NBindLength "reported" "result" stored_size.

(* The callee gives its caller one root for the receiver. The
   transferred permission describes the current three-item row. *)
Example read_current_size :
  linked_method_safe AppendSelf method_item stored_size (single_value 3%Z).
Proof. by apply derive_linked_method. Qed.

Example call_same_method :
  linked_method_safe AppendSelf method_item (NReturnLength "result") (single_value 7%Z).
Proof. by apply derive_linked_method. Qed.

Example count_after_second_append :
  linked_method_safe AppendSelf method_item measure_again (single_value 4%Z).
Proof. by apply derive_linked_method. Qed.

Example either_append_can_fail :
  linked_method_safe TryAppendSelf method_item measure_again
    (Report (Some (singleton_range 4)) true).
Proof. by apply derive_linked_method. Qed.

Example no_caller_after_miss :
  linked_method_safe Keep method_item measure_again only_error.
Proof. by apply derive_linked_method. Qed.

(* The caller can lose the effective slot, then reason by cases.
   The method appends one item. The primitive fallback does not
   change the list and can raise before the final read. *)
Example redispatch_after_transfer :
  linked_method_safe AppendSelf method_item (NCall Reconfigure "result" measure_again)
    (Report (Some (Interval 3 4)) true).
Proof. by apply derive_linked_method. Qed.

Definition unknown_item : named string (result_call hook) :=
  NBindItem "item" "x" 0 (NReturnObject "item").

Example inspect_unrelated :
  linked_method_safe AppendSelf unknown_item
    (NCall InspectRecord "result" (NReturnConstant 1%Z)) (single_value 1%Z).
Proof. by apply derive_linked_method. Qed.

Example reject_unjustified_method :
  inspect AppendSelf unknown_item (NReturnLength "result") = None.
Proof. done. Qed.

(* The primitive profile has no arbitrary user methods. Here the
   same callee is checked with a saved size and an impossible read. *)
Example primitive_bound_return :
  analyze_named_frames TrackUpdates 100%Z ListPayload "x" "result" info rows
    method_item stored_size = Some only_error.
Proof. done. Qed.
