From stdpp Require Import strings.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Interop
  CallStack NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP StackProgram ForcedSteps ForcedFrame ForcedStack ForcedReturn
  Block BlockControl BlockForced BlockResume CloseTrace SavedGlobalModel SavedGlobalProgram
  BoxedModel BoxedProgram BlockScalar NestedMeasure NestedCallerSteps.

Local Notation scalar := (ScalarValue (Id:=nat) 300).
Definition remaining_measure := ReturnCode (return_measure BoxSaved).
Definition measured_locals := scalar :: body_inputs length_args.
Definition measurement_save : block_save nat :=
  (FrameSave nested_pool measured_locals [] [],Some remaining_measure).

Local Ltac load_value w v :=
  eapply force_python; first
    (eapply unique_segment; eapply unique_instruction with (out:=Returned v) (after:=w); done).

Section Steps.
  Variable mode : length_mode.
  Local Notation p := (nested_program Expanded mode).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
  Local Notation native := (callbacks (reject_call 7)).
  Local Notation world := EchoInstalled.
  Local Notation start ks := (Dispatching 5 [2] ks).

  Lemma expanded_entry ks w :
    trace 4 (start ks) (w,None)
      (Executing (inl (start_block open_measure length_args)) ks) (w,None).
  Proof.
    apply (force_closed_entry nested_select (boxed_api mode) (nested_bodies Expanded) native
      MeasureBuiltin 5 [2] w ks open_measure [0] [3]).
    - done.
    - apply closed_measure_ok.
    - by eexists; reflexivity.
  Qed.

  Lemma expanded_suspend ks abort :
    let w := original_binding abort in
    trace 7 (Executing (inl (start_block open_measure length_args)) ks) (w,None)
      (Dispatching 3 [2] (inl measurement_save :: ks)) (w,None).
  Proof.
    intros w. load_value w (ObjectValue 2).
    eapply force_python.
    { eapply unique_segment. eapply unique_instruction with (out:=Returned scalar) (after:=w);
        first done.
      have Hread : effect_at (graph_length mode 2) w (Returned uncached_value) w.
      { unfold w. by destruct abort. }
      exact (lift_value_at (λ n, ScalarValue (Id:=nat) (length_Z n)) _ _ _ _ Hread). }
    eapply force_python; first (eapply unique_segment; apply unique_result).
    eapply force_python; first apply unique_store.
    load_value w (ObjectValue 3). load_value w (ObjectValue 2).
    eapply force_python.
    - eapply unique_segment.
      apply (unique_request (boxed_api mode) nested_pool measured_locals 3 [2] [] [] w).
    - exact (ForcedDone _ _ _).
  Qed.

  Lemma expanded_change ks w :
    let out := switch_answer w in
    trace (4 + response_steps out) (Dispatching 3 [2] ks) (w,None)
      (Returning out ks) (world,pending out).
  Proof.
    intros out. apply force_dispatch. load_value w (ObjectValue 2). load_value w (ObjectValue 13).
    eapply force_python.
    - eapply unique_segment. eapply unique_instruction; first done.
      exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w)).
    - unfold out.
      pose proof (force_block_response nested_select (boxed_api mode) (nested_bodies Expanded)
        native ks trigger_table (body_inputs [2]) (switch_answer w) world) as H.
      destruct (switch_answer w); exact H.
  Qed.

  (* After a successful switch the caller still has the old length
     300. The first attempted integer construction now raises 19. *)
  Lemma expanded_construct ks :
    trace 3 (Executing (inl (begin_segments nested_pool
        (ObjectValue 2 :: measured_locals) remaining_measure)) ks) (world,None)
      (Returning (Raised 19) ks) (world,Some 19).
  Proof.
    load_value EchoInstalled (ScalarValue (Id:=nat) 300). eapply force_python.
    - eapply unique_segment. eapply unique_instruction; first done.
      exact (lift_value_at ObjectValue _ _ _ _ (cached_at uncached_value world)).
    - exact (force_block_response nested_select (boxed_api mode) (nested_bodies Expanded)
        native ks nested_pool (ObjectValue 2 :: measured_locals) (Raised 19) world).
  Qed.

  Lemma expanded_after_switch ks :
    trace 6 (Returning (Returned 2) (inl measurement_save :: ks)) (world,None)
      (Returning (Raised 19) ks) (world,Some 19).
  Proof.
    exact (append (force_block_store nested_select (boxed_api mode) (nested_bodies Expanded)
      native ks nested_pool measured_locals remaining_measure 2 world) (expanded_construct ks)).
  Qed.

  Lemma expanded_abort ks :
    trace 2 (Returning (Raised 7) (inl measurement_save :: ks)) (world,Some 7)
      (Returning (Raised 7) ks) (world,Some 7).
  Proof. apply force_block_error. Qed.
End Steps.
