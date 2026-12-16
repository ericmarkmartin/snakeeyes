From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP StackProgram ForcedSteps ForcedStack ForcedFrame
  SavedGlobalModel SavedGlobalProgram SavedGlobalSteps
  Block BlockCheck BlockControl BlockCapture BlockForced.

Local Notation Obj := ObjectValue.
Local Notation slot := (block_save nat + unit)%type.

Definition saved_target_inputs f := Obj f :: body_inputs outer_args.
Definition saved_value_inputs f := Obj 2 :: saved_target_inputs f.
Definition keep_call (refresh : bool) :=
  ReturnCode ((if refresh then load_target else [ReadLocal 1]) ++ repeated_arguments).
Definition switch_slot f refresh : block_save nat :=
  (FrameSave target_table (saved_target_inputs f) [] [], Some (keep_call refresh)).
Definition echo_slot f callee : block_save nat :=
  (FrameSave target_table (saved_value_inputs f) [Obj 2;Obj 2;Obj callee]
    [ReadLocal 0;InvokeObject 4], None).
Definition picker_slot f : block_save nat :=
  (FrameSave target_table (saved_value_inputs f) [] [],None).
Definition suspended_block (saved : block_save nat) : slot := inl saved.

Local Ltac push_object w x :=
  eapply force_python; first
    (eapply unique_segment;
      eapply unique_instruction with (out:=Returned (ObjectValue x)) (after:=w); done).
Local Ltac read_target_name w :=
  eapply force_python; first
    (eapply unique_segment; eapply unique_instruction;
      [done|exact (lift_value_at ObjectValue _ _ _ _ (target_at w))]).
Local Ltac store_result :=
  eapply force_python; first (eapply unique_segment; apply unique_result);
  eapply force_python; first apply unique_store.

Section Steps.
  Variable refresh : bool.
  Local Notation p := (capture_program refresh).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation suspend k := (suspended_block k).
  Local Notation world := EchoInstalled.

  (* Capturing the callee is complete before switch gets control.
     Its slot survives in the saved locals, below the operand stack. *)
  Lemma capture_suspends ks w :
    trace 8 (Dispatching 10 outer_args ks) (w,None)
      (Dispatching 3 [2] (suspend (switch_slot (selected_target w) refresh) :: ks)) (w,None).
  Proof.
    apply force_dispatch. destruct refresh.
    all: push_object w 12; read_target_name w; store_result; push_object w 3; push_object w 2.
    all: eapply force_python;
        [eapply unique_segment;
          apply (unique_request binding_api target_table (saved_target_inputs (selected_target w))
            3 [2] [] [] w)|exact (ForcedDone _ _ _)].
  Qed.

  Lemma capture_switched ks w :
    trace (switch_cost w) (Dispatching 3 [2] ks) (w,None)
      (Returning (switch_answer w) ks) (world,pending (switch_answer w)).
  Proof.
    unfold switch_cost. apply force_dispatch. push_object w 2. push_object w 13.
    eapply force_python.
    { eapply unique_segment. eapply unique_instruction; first done.
      exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w)). }
    destruct (switch_answer w) as [x|e].
    - eapply force_python; first (eapply unique_segment; apply unique_result).
      eapply force_python; first by apply (unique_block_reply _ _ _ _ (Returned x) world); left.
      constructor.
    - eapply force_python; first by apply (unique_block_reply _ _ _ _ (Raised e) world); left.
      constructor.
  Qed.

  Lemma capture_failed ks k :
    trace 2 (Returning (Raised 7) (suspend k :: ks)) (world,Some 7)
      (Returning (Raised 7) ks) (world,Some 7).
  Proof.
    apply (force_resume p _ _ world (Raised 7)). destruct k as [[table inputs stack code] tail].
    eapply force_python.
    - apply (unique_block_reply _ _ _ _ (Raised 7) world). right. by exists 7.
    - constructor.
  Qed.
  Lemma capture_echo_suffix ks f callee :
    trace 6
      (Executing (inl (FrameCode target_table (saved_value_inputs f)
        (Evaluating [Obj callee] repeated_arguments),None)) ks) (world,None)
      (Dispatching 8 [12] (suspend (echo_slot f callee) :: ks)) (world,None).
  Proof.
    push_object world 2. push_object world 2.
    push_object world 12. read_target_name world. push_object world 12.
    eapply force_python.
    - eapply unique_segment.
      apply (unique_request binding_api target_table (saved_value_inputs f) 8 [12]
        [Obj 2;Obj 2;Obj callee] [ReadLocal 0;InvokeObject 4] world).
    - exact (ForcedDone _ _ _).
  Qed.

End Steps.

Section Resume.
  Variable refresh : bool.
  Local Notation p := (capture_program refresh).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation suspend k := (suspended_block k).
  Local Notation world := EchoInstalled.

  (* Only the refresh variant performs an extra global resolution.
     Before calling Echo, both versions have duplicated the callback
     result twice and still have the original local slot. *)
  Lemma capture_echo_request ks f :
    trace (if refresh then 11 else 10)
      (Returning (Returned 2) (suspend (switch_slot f refresh) :: ks)) (world,None)
      (Dispatching 8 [12] (suspend (echo_slot f (if refresh then 8 else f)) :: ks))
      (world,None).
  Proof.
    destruct refresh.
    all: apply (force_resume _ _ _ world (Returned 2)); store_result.
    - push_object world 12. read_target_name world.
      exact (capture_echo_suffix true ks f 8).
    - push_object world f. exact (capture_echo_suffix false ks f f).
  Qed.

  Lemma capture_echo_returns ks :
    trace 2 (Dispatching 8 [12] ks) (world,None)
      (Returning (Returned 12) ks) (world,None).
  Proof.
    apply force_dispatch.
    eapply force_native with (act:=Respond (Returned 12)) (after:=world).
    - intros act w. split; first by inversion 1. intros [-> ->]. constructor.
    - constructor.
  Qed.

  Lemma capture_apply ks f callee :
    trace 3 (Returning (Returned 12) (suspend (echo_slot f callee) :: ks)) (world,None)
      (Dispatching callee picker_args (suspend (picker_slot f) :: ks)) (world,None).
  Proof.
    apply (force_resume p _ _ world (Returned 12)). push_object world 2.
    eapply force_python.
    - eapply unique_segment.
      apply (unique_request binding_api target_table (saved_value_inputs f) callee
        picker_args [] [] world).
    - exact (ForcedDone _ _ _).
  Qed.

  Lemma capture_picker_returns ks :
    trace 4 (Dispatching 5 picker_args ks) (world,None)
      (Returning (Returned 12) ks) (world,None).
  Proof.
    apply force_dispatch. push_object world 12.
    eapply force_python; first (eapply unique_segment; apply unique_result).
    eapply force_python; first by apply (unique_block_reply _ _ _ _ (Returned 12) world); left.
    constructor.
  Qed.

  Lemma capture_arity_error ks :
    trace 2 (Dispatching 8 picker_args ks) (world,None)
      (Returning (Raised 7) ks) (world,Some 7).
  Proof.
    apply force_dispatch.
    eapply force_native with (act:=Respond (Raised 7)) (after:=world).
    - intros act w. split.
      + inversion 1; subst. unfold reject_call in *. naive_solver.
      + intros [-> ->]. constructor. done.
    - constructor.
  Qed.

  Lemma capture_picker_exit ks f :
    trace 3 (Returning (Returned 12) (suspend (picker_slot f) :: ks)) (world,None)
      (Returning (Returned 12) ks) (world,None).
  Proof.
    apply (force_resume p _ _ world (Returned 12)).
    eapply force_python; first (eapply unique_segment; apply unique_result).
    eapply force_python; first by apply (unique_block_reply _ _ _ _ (Returned 12) world); left.
    constructor.
  Qed.
End Resume.
