From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeStack CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP StackProgram ForcedSteps ForcedStack ForcedFrame
  ForcedReturn ForcedBoxing SavedGlobalModel SavedGlobalProgram BoxedModel BoxedProgram.

Local Notation locals := (body_inputs length_args).
Local Notation saved := (frame_save nat + unit)%type.
Local Notation Obj := ObjectValue.

(* The dynamic caller suspends with an extra root and an invocation
   still to run. The checked one resumes directly into arithmetic. *)
Definition length_saved f : saved := inl (FrameSave target_table locals [Obj f] [InvokeObject 1]).
Definition length_fast : saved := inl (FrameSave target_table locals [] [MeasureLength;MakeInteger]).
Definition length_tail : saved := inl (FrameSave target_table locals [] []).
Definition inline_at (opt : bool) w :=
  if opt then match w with EchoInstalled => false | _ => true end else false.
Definition length_cont opt w :=
  if inline_at opt w then length_fast else length_saved (selected_target w).
Definition length_start_cost opt w := if inline_at opt w then 4 else 6.
Definition length_tail_cost mode :=
  match mode with CacheHit => 4 | BadSize => 2 | OutOfMemory => 3 end.

Section Trace.
  Variable opt : bool.
  Variable mode : length_mode.
  Local Notation p := (boxed_program opt mode).
  Local Notation api := (boxed_api mode).
  Local Notation trace := (forced (stack_sequence p)).
  Local Ltac push w x :=
    eapply force_python;
      [eapply unique_instruction with (out := Returned (ObjectValue x)) (after := w); done|].

  Lemma length_suspends ks w :
    trace (length_start_cost opt w) (Dispatching 10 length_args ks) (w,None)
      (Dispatching 3 [2] (length_cont opt w :: ks)) (w,None).
  Proof.
    have Hget := lift_value_at ObjectValue _ _ _ _ (target_at w).
    unfold length_start_cost, length_cont. destruct opt, w; apply force_dispatch.
    all: match type of Hget with effect_at _ ?s _ _ =>
      try (push s 12; eapply force_python; [eapply unique_instruction; [done|exact Hget]|]);
      push s 3; push s 2; eapply force_python;
        [first [apply (unique_request api target_table locals 3 [2] [] [MeasureLength;MakeInteger] s)
          | apply (unique_request api target_table locals 3 [2] [Obj (selected_target s)] [InvokeObject 1] s)]
        |constructor] end.
  Qed.

  Lemma length_argument ks w :
    trace (4 + response_steps (switch_answer w)) (Dispatching 3 [2] ks) (w,None)
      (Returning (switch_answer w) ks) (EchoInstalled,pending (switch_answer w)).
  Proof.
    apply force_dispatch. push w 2. push w 13.
    apply force_return_instruction; [done|done|].
    exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w)).
  Qed.

  Lemma call_length_target ks f :
    trace 2 (Returning (Returned 2) (length_saved f :: ks)) (EchoInstalled,None)
      (Dispatching f [2] (length_tail :: ks)) (EchoInstalled,None).
  Proof.
    apply (force_resume p _ _ EchoInstalled (Returned 2)).
    eapply force_python.
    { apply (unique_request api target_table locals f [2] [] [] EchoInstalled). }
    constructor.
  Qed.

  Lemma perform_length table inputs ks :
    trace (length_tail_cost mode)
      (Executing (inl (FrameCode table inputs
        (Evaluating [Obj 2] [MeasureLength;MakeInteger]))) ks) (EchoInstalled,None)
      (Returning (length_reply mode) ks) (EchoInstalled,pending (length_reply mode)).
  Proof.
    destruct mode.
    - apply (force_measure_box _ (boxed_api CacheHit) _ _ _ _
        cached_ints ks 2 EchoInstalled cached_value EchoInstalled (Returned 17) EchoInstalled);
        [done|by intros|apply cached_at].
    - apply force_measure_error. by intros.
    - apply (force_measure_box _ (boxed_api OutOfMemory) _ _ _ _
        cached_ints ks 2 EchoInstalled uncached_value EchoInstalled (Raised 19) EchoInstalled);
        [done|by intros|apply cached_at].
  Qed.

  Lemma inlined_length ks :
    trace (1 + length_tail_cost mode)
      (Returning (Returned 2) (length_fast :: ks)) (EchoInstalled,None)
      (Returning (length_reply mode) ks) (EchoInstalled,pending (length_reply mode)).
  Proof.
    apply (force_resume p _ _ EchoInstalled (Returned 2)). apply perform_length.
  Qed.

  Lemma entered_length ks :
    trace (2 + length_tail_cost mode) (Dispatching 5 [2] ks) (EchoInstalled,None)
      (Returning (length_reply mode) ks) (EchoInstalled,pending (length_reply mode)).
  Proof.
    apply force_dispatch. push EchoInstalled 2. apply perform_length.
  Qed.

  Lemma entered_shadow ks :
    trace 2 (Dispatching 8 [2] ks) (EchoInstalled,None)
      (Returning (Returned 2) ks) (EchoInstalled,None).
  Proof.
    apply force_dispatch.
    eapply force_native with (act := Respond (Returned 2)) (after := EchoInstalled).
    - intros act w. split; first by inversion 1. intros [-> ->]. constructor.
    - constructor.
  Qed.

  Lemma length_done ks out :
    trace (S (response_steps out)) (Returning out (length_tail :: ks))
      (EchoInstalled,pending out) (Returning out ks) (EchoInstalled,pending out).
  Proof. apply force_tail_resume. Qed.

  Lemma length_aborted ks stack code :
    trace 2 (Returning (Raised 7) (inl (FrameSave target_table locals stack code) :: ks))
      (EchoInstalled,Some 7) (Returning (Raised 7) ks) (EchoInstalled,Some 7).
  Proof. apply force_error_resume. Qed.
End Trace.
