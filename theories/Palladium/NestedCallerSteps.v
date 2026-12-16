From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP StackProgram ForcedSteps ForcedFrame ForcedStack ForcedReturn
  Block BlockControl BlockForced BlockResume SavedGlobalModel SavedGlobalProgram BoxedModel
  NestedMeasure NestedCaller.

Local Open Scope string_scope.

Definition query_save : block_save nat :=
  (FrameSave target_table (body_inputs [2]) [] [],None).

Section Steps.
  Variable profile : measurement_profile.
  Variable mode : length_mode.
  Local Notation p := (nested_program profile mode).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation runtime := (nested_runtime profile mode).
  Local Notation bodies := (nested_bodies profile).
  Local Notation native := (callbacks (reject_call 7)).
  Local Notation world := EchoInstalled.

  Lemma query_request ks w :
    nested_statement profile w = nested_query ->
    trace 5 (Dispatching 10 [2] ks) (w,None)
      (Dispatching (selected_target w) [2] (inl query_save :: ks)) (w,None).
  Proof.
    intros Hstmt. apply force_dispatch.
    change (trace 4 (Executing (inl (start_block (Block []
      (Body 9 ["x"] target_table (nested_statement profile w))) [2])) ks) (w,None)
      (Dispatching (selected_target w) [2] (inl query_save :: ks)) (w,None)).
    rewrite Hstmt.
    eapply force_python; first (eapply unique_segment;
      eapply unique_instruction with (out:=Returned (ObjectValue 12)) (after:=w); done).
    eapply force_python.
    { eapply unique_segment. eapply unique_instruction with
        (out:=Returned (ObjectValue (selected_target w))) (after:=w); first done.
      destruct profile; exact (lift_value_at ObjectValue _ _ _ _ (target_at w)). }
    eapply force_python; first (eapply unique_segment;
      eapply unique_instruction with (out:=Returned (ObjectValue 2)) (after:=w); done).
    eapply force_python.
    - eapply unique_segment. apply (unique_request runtime target_table (body_inputs [2])
        (selected_target w) [2] [] [] w).
    - exact (ForcedDone _ _ _).
  Qed.

  Lemma query_echo ks :
    trace 2 (Dispatching 8 [2] ks) (world,None)
      (Returning (Returned 2) ks) (world,None).
  Proof.
    apply force_dispatch.
    eapply force_native with (act:=Respond (Returned 2)) (after:=world).
    - intros act w. split; first by inversion 1. intros [-> ->]. constructor.
    - constructor.
  Qed.

  Lemma query_unwind out :
    trace (S (response_steps out) + 1)
      (Returning out [inl query_save]) (world,pending out)
      (Finished out) (world,pending out).
  Proof.
    eapply forced_append; last apply force_finish.
    apply (force_block_tail nested_select runtime bodies native).
  Qed.

  Theorem query_rebound :
    trace 11 (Dispatching 10 [2] []) (world,None)
      (Finished (Returned 2)) (world,None).
  Proof.
    have Hquery := query_request [] EchoInstalled ltac:(by destruct profile).
    exact (forced_append _ _ _ _ _ _ _ _ _ Hquery
      (forced_append _ _ _ _ _ _ _ _ _ (query_echo _) (query_unwind (Returned 2)))).
  Qed.
End Steps.
