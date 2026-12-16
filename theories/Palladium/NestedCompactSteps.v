From stdpp Require Import strings.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  ExpressionEffects FrameControl StackWP ForcedSteps ForcedFrame ForcedStack
  Block BlockControl BlockForced BlockResume ScalarObservation
  SavedGlobalModel SavedGlobalProgram BoxedModel BlockLengthSlot NestedMeasure
  NestedCaller NestedServices.

Definition compact_steps (abort : bool) := if abort then 3 else 4.
Definition compact_exit (abort : bool) : expression_result nat :=
  if abort then Raised 7 else Returned (ScalarValue 300).

(* The checked compressed body and the inlined caller use exactly
   the same three instructions. They differ in the code table and
   the enclosing participant. *)
Local Ltac load_receiver w :=
  eapply force_python; first (eapply unique_segment;
    eapply unique_instruction with (out:=Returned (ObjectValue 2)) (after:=w); done).

Section Steps.
  Variable mode : length_mode.
  Local Notation trace profile := (forced (stack_sequence (nested_program profile mode))).
  Local Notation world := EchoInstalled.

  Lemma compact_measure abort :
    effect_at (observed_scalar (measure_action mode 2))
      (original_binding abort) (compact_exit abort) world.
  Proof.
    have H := measure_at mode (original_binding abort). by destruct mode,abort.
  Qed.

  Lemma compact_body profile table ks abort :
    let w := original_binding abort in
    let start := begin_segments table (body_inputs [2]) (ReturnCode measured_ops) in
    profile ≠ Expanded ->
    trace profile (compact_steps abort) (Executing (inl start) ks) (w,None)
      (Returning (query_result w) ks) (world,pending (query_result w)).
  Proof.
    intros w start Hprofile. unfold compact_steps.
    destruct abort; unfold start, w.
    - load_receiver PickAndRaise. eapply force_python.
      + eapply unique_segment. eapply unique_instruction with
          (out:=Raised 7) (after:=world); first done.
        destruct profile; first done. all: exact (compact_measure true).
      + eapply force_python; first by apply (unique_block_reply _ _ _ _ (Raised 7) world); left.
        constructor.
    - load_receiver PickInstalled. eapply force_python.
      + eapply unique_segment. eapply unique_instruction with
          (out:=Returned (ScalarValue 300)) (after:=world); first done.
        destruct profile; first done. all: exact (compact_measure false).
      + eapply force_python.
        * eapply unique_segment. eapply unique_instruction with (out:=Raised 19) (after:=world);
            first done.
          destruct profile; first done.
          all: exact (lift_value_at ObjectValue _ _ _ _ (cached_at uncached_value world)).
        * eapply force_python; first by apply (unique_block_reply _ _ _ _ (Raised 19) world); left.
          constructor.
  Qed.

  Lemma compressed_steps ks abort :
    let w := original_binding abort in
    trace Compressed (S (compact_steps abort)) (Dispatching 5 [2] ks) (w,None)
      (Returning (query_result w) ks) (world,pending (query_result w)).
  Proof.
    intros w. apply force_dispatch.
    exact (compact_body Compressed (Pools [] []) ks abort ltac:(done)).
  Qed.

  Lemma inlined_steps ks abort :
    let w := original_binding abort in
    trace Inlined (S (compact_steps abort)) (Dispatching 10 [2] ks) (w,None)
      (Returning (query_result w) ks) (world,pending (query_result w)).
  Proof.
    intros w. apply force_dispatch.
    pose proof (compact_body Inlined target_table ks abort ltac:(done)) as H.
    by destruct abort.
  Qed.
End Steps.
