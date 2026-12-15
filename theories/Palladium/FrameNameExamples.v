From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Initialization Measurements Examples Named
  Lowering NamedExamples ReturnObject ReturnSequences ReturnExamples FrameLink FrameBounds FrameSafety
  FrameExamples NamedFrames.

Local Open Scope string_scope.
Local Notation machine := (named_linked_machine (Name := string) example_model).
Local Notation start h items := (sequence_start h 3 receiver_header ListPayload items).
Local Notation application n next := (apply_named [("list",3)] (named_take n) "x" next).

Definition named_frames_safe h items n next φ :=
  adequate (Λ := machine) NotStuck (application n next) (inl ((start h items,None),None))
    (caller_exit objects φ).

(* The caller's argument has a new name. Only the published object
   passes to this scope, including its linear payload permission. *)
Definition append_in_caller := named_measure "old" "new" "new".

Example named_frames_restore_self :
  named_frames_safe self_heap [3] 0 append_in_caller appended_exit.
Proof.
  eapply lift_frames; [reflexivity|reflexivity|exact caller_restores_self_edge].
Qed.

Example named_frames_complete :
  ∃ k σ, k <= 10 ∧ language.nsteps (Λ := machine) k
    ([application 0 append_in_caller],inl ((start self_heap [3],None),None)) []
    ([named_value (Returned 1%Z)],inr σ) ∧ σ.2 = None ∧
    object_at (objects σ.1) 3 (sequence_record receiver_header (Published ListPayload [3])).
Proof.
  destruct caller_self_completes as (k & σ & Hbound & Hrun & Hpending & Hobj).
  have Hlower : lower_link (application 0 append_in_caller) =
      Some (Callee (Running [3] (take_item 0)) (measure_twice AppendSelf (ReturnScalar 0)))
    by done.
  destruct (reflect_steps example_model _ _ _ _ _ _ Hlower Hrun)
    as (d & q & τ & [= <- <-] & Hq & Hnamed).
  have Hv := linked_results _ _ Hq.
  destruct q as [q arg next|[xs zs b|out|xs zs err name no]]; try discriminate.
  injection Hv as ->. by exists k, σ.
Qed.

Definition named_inspect : named string hook :=
  NCall InspectRecord "x" (NReturnConstant 1).

Example named_frames_detach :
  named_frames_safe (starting_heap ListPayload) receiver_items 0 named_inspect
    (λ out _, out = Returned 1%Z).
Proof. eapply lift_frames; [reflexivity|reflexivity|exact caller_inspects_detached]. Qed.

Example named_frames_abort :
  named_frames_safe (starting_heap ListPayload) receiver_items 2 append_in_caller
    (λ out σ, out = Raised 5 ∧ σ.2 = Some 5).
Proof. eapply lift_frames; [reflexivity|reflexivity|apply failed_callee_skips_caller]. Qed.

Example caller_scope_is_fresh :
  lower_link (application 0 (NReturnLength "list")) = None ∧
  lower_link (application 0 (NReturnLength "item")) = None.
Proof. done. Qed.
