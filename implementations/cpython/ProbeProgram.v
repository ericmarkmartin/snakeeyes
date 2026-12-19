From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride
  Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame ExpressionHook
  ExpressionRelayHook FrameControl FrameCaller FrameSteps FrameStackRuns StackProgram StackRuns
  StackCallbacks ExpressionProduct FrameProduct.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import VectorServices VectorProbeInstance ProbeRelay.

Local Open Scope nat_scope.

Definition probe_reject : resolution (observed * state) nat := keep_c (reject_call 7).
Definition probe_native s :=
  native_with_resolver probe_pointers (method_entry probe_pointers symbols_here)
    (vector_service probe_pointers probe_sites (probe_pick s)) probe_reject.
Definition probe_program s model :=
  mixed choose_entry (frame_participant (callback_interface model) callback_bodies) (probe_native s).

Section Program.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Local Notation api := (callback_interface model).
  Local Notation p := (probe_program s model).
  Local Notation m := (stack_semantics p).

  Lemma probe_caller log σ r after :
    call m 13 [10;11] ((hook_start,log),σ) r after <->
    call m 10 [11] ((hook_start,log),σ) r after.
  Proof.
    rewrite (call_selected m 13 [10;11] _ (PythonFrame CallerFrame) eq_refl).
    rewrite (executed_python choose_entry api callback_bodies (probe_native s) CallerFrame).
    exact (caller_body_execution (replace_calls api (call m)) 14 10 11 _ _ _).
  Qed.

  (* The Python reader changes the hook graph and may raise. Its
     projection onto the suspended native state is the identity. *)
  Lemma probe_reader log σ answer final :
    effect_at (get model Attribute 2 6) hook_start answer final ->
    call m 11 [] ((hook_start,log),σ) (name_exception (λ _ : unit,7) answer) ((final,log),σ).
  Proof.
    intros Hget.
    rewrite (call_selected m 11 [] ((hook_start,log),σ) (PythonFrame ReaderFrame) eq_refl).
    rewrite (executed_python choose_entry api callback_bodies (probe_native s) ReaderFrame).
    rewrite (frame_product read_body (extend_expression (list nat) (field_api model))
      (call m) [] _ compile_read); last by repeat constructor.
    split; last done.
    have Hread := frame_product read_body (field_api model)
      (call_object (extend_expression (list nat) (field_api model))) [] _ compile_read
      ltac:(by repeat constructor).
    rewrite (Hread _ _ _ _ _). split; last done.
    by apply (read_execution _ _ _ Hget).
  Qed.
End Program.
