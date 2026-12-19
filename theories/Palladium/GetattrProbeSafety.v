From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine
  ExpressionFrame ExpressionExact ExpressionTyping ExpressionBoundary ExpressionAgreement
  FrameExact GetattrModel GetattrTyping GetattrSafety GetattrDefault GetattrFallback
  GetattrFallbackSafety GetattrProbe SavedGlobalModel SavedGlobalProgram SavedGlobalSupport.

Import AttrSite AttrDefault AttrFallback ProbeSite.
Local Notation inputs := (body_inputs (args AbsentField)).
Local Notation lift proof := (lift_value_at ObjectValue _ _ _ _ proof).

(* The caller's initial environment contains target 5. Only the
   successfully rebound environment can reach lookup at name 12.
   Thus this caller admits the probe even though the error cleanup
   policy differs elsewhere. A failed default has no such site. *)
Theorem probe_prefix valid abort :
  AtEntry.compatible (fast valid) (checked true valid) target_table inputs
    code [] (original_binding abort).
Proof.
  eapply AtEntry.determined with (out := Returned (ObjectValue 12))
    (t := original_binding abort); [by intros|by intros|].
  eapply AtEntry.determined; first exact (lift (target_at (original_binding abort))).
  { exact (lift (target_at (original_binding abort))). }
  eapply AtEntry.determined with (out := Returned (ObjectValue 2))
    (t := original_binding abort); [by intros|by intros|].
  eapply AtEntry.determined with (out := Returned (ObjectValue 12))
    (t := original_binding abort); [by intros|by intros|].
  eapply AtEntry.determined with (out := Returned (ObjectValue 3))
    (t := original_binding abort); [by intros|by intros|].
  eapply AtEntry.determined; first exact (lift (fetch_at valid (original_binding abort))).
  { exact (lift (fetch_at valid (original_binding abort))). }
  destruct abort; first done.
  eapply AtEntry.determined; first exact (lift (lookup_at AbsentField (name valid))).
  - exact (lift (after_default valid (name valid))).
  - done.
Qed.

Theorem probe_typed `{!objectsG Σ nat} γ valid abort :
  expression_typed (checked true valid) target_table inputs γ binding_heap
    (private_roots (global_extra γ)) (attr_result (result valid AbsentField abort))
    [] code (original_binding abort).
Proof.
  eapply AtEntry.transfer; [exact (probe_prefix valid abort)|apply attr_default_typed].
Qed.

Theorem probe_safe valid abort :
  attr_safe (checked true valid) inputs code (original_binding abort)
    (result valid AbsentField abort).
Proof.
  apply (AtEntry.safe _ _ _ _ _ _ _ _ (probe_prefix valid abort)).
  apply getattr_default_safe.
Qed.

Theorem probe_executes valid abort :
  effect_at (frame_execution body (checked true valid) (args AbsentField))
    (original_binding abort) (result valid AbsentField abort) EchoInstalled.
Proof.
  intros r t. rewrite -(executed valid AbsentField abort r t).
  symmetry. apply (AtEntry.same_frame _ _ _ _ code); [done|apply probe_prefix].
Qed.

(* The slot-only route would reinstall the saved target during error
   cleanup. Looking only at the final return identity misses this. *)
Theorem stale_execution valid :
  effect_at (frame_execution body (checked false valid) (args AbsentField))
    PickInstalled (Returned (name valid)) PickInstalled.
Proof.
  apply exact_frame; first by exists code.
  eapply exact_call with (f := 5) (mid := PickInstalled) (ready := EchoInstalled)
    (xs := [2;12;name valid]).
  - eapply exact_global with (name := 12) (key := target_key) (out := Returned 5); first done.
    exact (target_at PickInstalled).
  - eapply exact_cons with (x := 2); first by apply exact_local.
    eapply exact_cons with (x := 12); first by apply exact_local.
    eapply exact_cons with (x := name valid); last apply exact_no_args.
    eapply exact_call with (f := 3) (mid := PickInstalled) (ready := PickInstalled)
      (xs := []) (out := Returned (name valid)).
    + by apply exact_local.
    + apply exact_no_args.
    + exact (fetch_at valid PickInstalled).
  - apply through_slot.
Qed.

Example changed_global :
  frame_execution body (checked true false) (args AbsentField) PickInstalled
    (Returned 2) EchoInstalled ∧
  frame_execution body (checked false false) (args AbsentField) PickInstalled
    (Returned 2) PickInstalled ∧
  selected_target EchoInstalled ≠ selected_target PickInstalled.
Proof.
  split; first by apply (probe_executes false false).
  split; [by apply stale_execution|done].
Qed.

Lemma stale_incompatible valid :
  ¬ AtEntry.compatible (checked true valid) (checked false valid) target_table inputs
      code [] PickInstalled.
Proof.
  intros Hagree.
  have Hrun : frame_execution body (checked true valid) (args AbsentField)
      PickInstalled (Returned (name valid)) EchoInstalled.
  { by apply (probe_executes valid false). }
  apply (proj1 (AtEntry.same_frame _ _ body _ code _ _ _ (lowered AbsentField) Hagree)) in Hrun.
  by apply stale_execution in Hrun as [_ H].
Qed.
