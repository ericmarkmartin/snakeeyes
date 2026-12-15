From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named Analysis
  InferAdequacy ReturnObject ReturnSafety FrameAnalysis MethodEffect MethodAppend MethodItem
  ObjectMethods ObjectMethodSafety.

Local Open Scope string_scope.
Local Notation rows := (Some (alias_bits 3 receiver_items)).
Local Notation info := (starting_facts receiver_items).
Local Notation table f := (replace_override 7 f 7%Z).
Local Notation inspect mode f := (inspect_object_methods mode 100%Z ListPayload (table f) "x" info rows).

Definition safe_delivery f body r :=
  adequate (Λ := named_machine (Name := string) (return_model
    (effectful_methods example_model 5 (table f)))) NotStuck
    (NamedFrame [("x",3)] [] body) ((initial_state ListPayload,None),None)
    (object_exit objects (object_report_valid 5 3 r)).

Lemma checked_delivery mode f body r :
  inspect mode f body = Some r -> safe_delivery f body r.
Proof.
  apply (inspect_object_methods_sound mode 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x" (table f));
    [by apply check_closed_exact|done|by apply check_live_exact].
Qed.

Definition delivered_receiver n slot b :=
  ObjectReport (SequenceResult ListPayload (Facts n (Some slot))) b.

(* Index 2 did not exist before the call. On every successful exit
   the returned identity is 3 and its current list holds three items. *)
Example checked_self_after_length :
  safe_delivery TryAppendSelf method_item (delivered_receiver (Some 3) (Override 7) true).
Proof. by apply (checked_delivery TrackUpdates). Qed.

Example checked_total_append :
  safe_delivery AppendSelf method_item (delivered_receiver (Some 3) (Override 7) false).
Proof. by apply (checked_delivery TrackUpdates). Qed.

(* Returning exactly the same scalar gives no right to access index 2. *)
Example checked_keep_fails : safe_delivery Keep method_item returns_error.
Proof. by apply (checked_delivery TrackUpdates). Qed.

Example checked_clear_fails : safe_delivery ClearList method_item returns_error.
Proof. by apply (checked_delivery TrackUpdates). Qed.

Example lost_method_rejected : inspect ForgetWrites TryAppendSelf method_item = None.
Proof. done. Qed.

Definition return_after_clear test : named string (result_call hook) :=
  NCopy "y" "x" (NBindLength "saved" "x"
    (NCall (Invoke ClearList) "y" (NBindLength "fresh" "y"
      (NIfZero test (NReturnObject "x") (NBindItem "item" "x" 0 (NReturnObject "item")))))).

Example checked_fresh :
  safe_delivery Keep (return_after_clear "fresh") (delivered_receiver (Some 0) StoredLength false).
Proof. by apply (checked_delivery TrackUpdates). Qed.

Example checked_saved : safe_delivery Keep (return_after_clear "saved") returns_error.
Proof. by apply (checked_delivery TrackUpdates). Qed.

(* The unknown read and both branches have to be checked. A successful
   read of a forgotten cell gets a live root with unknown identity. *)
Example checked_forgotten_payload :
  safe_delivery Keep (return_after_clear "fresh") (ObjectReport LiveResult true).
Proof. by apply (checked_delivery ForgetWrites). Qed.

(* When the alternative path always raises, it cannot invalidate
   the identity or slot evidence returned by the normal branch. *)
Definition checked_or_raise : named string (result_call hook) :=
  NCall (Invoke ClearList) "x" (NBindLength "n" "x"
    (NIfZero "n" (NReturnObject "x") (NCall (Invoke AbortCall) "x" (NReturnObject "x")))).

Example checked_single_return :
  safe_delivery Keep checked_or_raise (delivered_receiver None StoredLength true).
Proof. by apply (checked_delivery ForgetWrites). Qed.
