From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named Analysis
  ReturnObject ReturnSafety FrameAnalysis FrameSafety NamedFrames MethodEffect DynamicMethods
  ObjectMethodSafety MethodFrames MethodFrameChecks.

Local Open Scope string_scope.
Local Notation inspect :=
  (inspect_object_table TrackUpdates 100%Z 3 ListPayload receiver_items "x" []).
Local Notation active := (effectful_methods example_model 5 (table_lookup [])).
Local Notation machine := (named_machine (Name := string) (return_model active)).
Local Notation start := (initial_state ListPayload).

Definition handled_delivery body r :=
  adequate (Λ := machine) NotStuck (NamedFrame [("x",3)] [] body) ((start,None),None)
    (object_exit objects (object_report_valid 5 3 r)).

Lemma derive_handled body r : inspect body = Some r -> handled_delivery body r.
Proof.
  apply (inspect_object_table_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x");
    [by apply check_closed_exact|done|by apply check_live_exact].
Qed.

Definition select_new : named string (result_call hook) :=
  NBindItem "picked" "x" 2 (NReturnObject "picked").

Definition guarded_append handler : named string (result_call hook) :=
  NCopy "y" "x" (NTryCall (Invoke TryAppendSelf) "y" select_new "error" handler).

Definition retry_body :=
  NCall (Invoke InspectRecord) "error" (NCall (Invoke AppendSelf) "x" select_new).
Definition retry_item := guarded_append retry_body.

Definition appended_report err :=
  ObjectReport (SequenceResult ListPayload (Facts (Some 3) (Some StoredLength))) err.

(* The immediate return and the successful retry both publish x.
   The original exception is available for inspection only after
   capture, with the pending slot already cleared. *)
Example checked_retry_item : handled_delivery retry_item (appended_report false).
Proof. by apply derive_handled. Qed.

Example checked_retry_caller :
  adequate (Λ := named_linked_machine (Name := string) active) NotStuck
    (apply_named [("x",3)] retry_item "result" (NReturnLength "result"))
    (inl ((start,None),None))
    (caller_exit objects (λ out _, admits 5 (single_value 3%Z) out)).
Proof.
  apply (inspect_method_frames_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x" "result" []);
    [by apply check_closed_exact|done|by apply check_live_exact|done].
Qed.

(* Without a retry, the handler's item read still has the old bounds. *)
Example missing_retry_can_raise :
  handled_delivery (guarded_append select_new) (appended_report true).
Proof. by apply derive_handled. Qed.

Definition copied_rethrow := NCopy "saved" "error"
  (NCall (Invoke InspectRecord) "saved" (NRaiseLocal "saved")).
Example checked_copied_rethrow :
  handled_delivery (guarded_append copied_rethrow) (appended_report true).
Proof. by apply derive_handled. Qed.

Definition nested_rethrow : named string (result_call hook) :=
  NTryCall (Invoke AbortCall) "x" (NReturnObject "x") "outer"
    (NTryCall (Invoke AbortCall) "outer" (NReturnObject "outer") "inner" (NRaiseLocal "outer")).

Example checked_older_capture : handled_delivery nested_rethrow returns_error.
Proof. by apply derive_handled. Qed.

Example reject_non_exception :
  inspect (guarded_append (NRaiseLocal "x")) = None ∧
  inspect (guarded_append (NBindItem "item" "x" 0 (NRaiseLocal "item"))) = None.
Proof. done. Qed.

(* A dead handler can never consume its alleged exception. *)
Example skip_dead_handler :
  handled_delivery (NTryCall (Invoke Keep) "x" (NReturnObject "x") "unused" (NRaiseLocal "x"))
    (ObjectReport (SequenceResult ListPayload (Facts (Some 2) (Some StoredLength))) false).
Proof. by apply derive_handled. Qed.
