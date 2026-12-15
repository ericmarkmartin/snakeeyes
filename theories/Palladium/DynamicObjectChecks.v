From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named Analysis InferAdequacy
  ReturnObject ReturnSafety FrameAnalysis FrameSafety NamedFrames MethodEffect DynamicMethods
  ObjectMethodSafety MethodFrames MethodFrameChecks.

Local Open Scope string_scope.

(* Both methods report 7. Nothing following reconfiguration tells
   the callee whether either of them is installed. *)
Definition edits : method_table :=
  [(Override 7,(AppendSelf,7%Z)); (Override 8,(ClearList,7%Z))].

Definition changed_item : named string (result_call hook) :=
  NCopy "alias" "x" (NCall (Invoke Reconfigure) "alias"
    (NBindLength "n" "x" (NBindItem "picked" "alias" 2 (NReturnObject "picked")))).

Definition checked_pick :=
  ObjectReport (SequenceResult ListPayload (Facts (Some 3) (Some (Override 7)))) true.

Local Notation model table := (effectful_methods example_model 5 (table_lookup table)).
Local Notation start := (initial_state ListPayload).
Local Notation machine table := (named_machine (Name := string) (return_model (model table))).
Local Notation inspect table :=
  (inspect_object_table TrackUpdates 100%Z 3 ListPayload receiver_items "x" table).

Definition dynamic_pick table report :=
  adequate (Λ := machine table) NotStuck (NamedFrame [("x",3)] [] changed_item)
    ((start,None),None) (object_exit objects (object_report_valid 5 3 report)).

Lemma derive_dynamic_pick table r :
  inspect table changed_item = Some r -> dynamic_pick table r.
Proof.
  apply (inspect_object_table_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x");
    [by apply check_closed_exact|done|by apply check_live_exact].
Qed.

(* The third position was out of bounds before the call. Only the
   append case can return a value. All other paths propagate error. *)
Example success_identifies_method : dynamic_pick edits checked_pick.
Proof. by apply derive_dynamic_pick. Qed.

Example no_append_no_success :
  dynamic_pick [(Override 7,(Keep,7%Z)); (Override 8,(ClearList,7%Z))] returns_error.
Proof. by apply derive_dynamic_pick. Qed.

Example shadowed_method_never_runs :
  dynamic_pick ((Override 7,(Keep,7%Z)) :: edits) returns_error.
Proof. by apply derive_dynamic_pick. Qed.

Example fallback_alone_misses : dynamic_pick [] returns_error.
Proof. by apply derive_dynamic_pick. Qed.

(* If the caller runs, it can safely use the recovered method. Its
   first call appends a fourth entry, then it reads the stored size. *)
Example caller_recovers_method :
  adequate (Λ := named_linked_machine (Name := string) (model edits)) NotStuck
    (apply_named [("x",3)] changed_item "result" measure_again)
    (inl ((start,None),None))
    (caller_exit objects (λ out _, admits 5 (Report (Some (singleton_range 4)) true) out)).
Proof.
  apply (inspect_method_frames_sound TrackUpdates 100%Z 5 (starting_heap ListPayload)
    3 receiver_header ListPayload receiver_items "x" "result" edits);
    [by apply check_closed_exact|done|by apply check_live_exact|done].
Qed.
