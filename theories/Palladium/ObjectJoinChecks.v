From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named Analysis
  ReturnObject ReturnSafety FrameAnalysis FrameSafety NamedFrames MethodEffect DynamicMethods
  ObjectMethodSafety MethodFrames MethodFrameChecks DynamicObjectChecks.

Local Open Scope string_scope.

(* Keep the receiver rather than asking for a particular item.
   Multiple implementations can now succeed. *)
Definition return_after_dispatch next : named string (result_call hook) :=
  NCall (Invoke Reconfigure) "x" (NBindLength "size" "x" next).
Definition return_receiver := return_after_dispatch (NReturnObject "x").
Definition reset_receiver :=
  return_after_dispatch (NCall (Invoke (Install StoredLength)) "x" (NReturnObject "x")).
Definition preserves_count : method_table := [(Override 7,(Keep,7%Z))].

Local Notation model table := (effectful_methods example_model 5 (table_lookup table)).
Local Notation start := (initial_state ListPayload).
Local Notation report count slot := (ObjectReport (SequenceResult ListPayload (Facts count slot)) true).

Definition common_exit table body count slot :=
  adequate (Λ := named_machine (Name := string) (return_model (model table))) NotStuck
    (NamedFrame [("x",3)] [] body) ((start,None),None)
    (object_exit objects (object_report_valid 5 3 (report count slot))).

Lemma derive_common_exit table body count slot :
  inspect_object_table TrackUpdates 100%Z 3 ListPayload receiver_items "x" table body =
    Some (report count slot) ->
  common_exit table body count slot.
Proof.
  apply (inspect_object_table_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x");
    [by apply check_closed_exact|done|by apply check_live_exact].
Qed.

Example count_independent_of_method :
  common_exit preserves_count return_receiver (Some 2) None.
Proof. by apply derive_common_exit. Qed.

Example method_independent_of_count :
  common_exit edits reset_receiver None (Some StoredLength).
Proof. by apply derive_common_exit. Qed.

Example receiver_independent_of_both : common_exit edits return_receiver None None.
Proof. by apply derive_common_exit. Qed.

(* The caller receives the mutable row even when its count and
   method are both unknown. It can restore known facts by writing. *)
Example clear_after_unknown_edit :
  adequate (Λ := named_linked_machine (Name := string) (model edits)) NotStuck
    (apply_named [("x",3)] return_receiver "result" (NCall ClearList "result" stored_size))
    (inl ((start,None),None))
    (caller_exit objects (λ out _, admits 5 (Report (Some (singleton_range 0)) true) out)).
Proof.
  apply (inspect_method_frames_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x" "result" edits);
    [by apply check_closed_exact|done|by apply check_live_exact|done].
Qed.
