From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop ExceptionStack NativeExamples
  CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression FrameSteps FrameProjection StackProgram
  Flow FlowControl FlowRuns FlowBody ParticipantSum TailService DescriptorLower DescriptorFlow
  StoredSelect StoredProjection PrivateExample GetterHeap GetterProgram
  OperandProgram OperandPreview OperandLayout OperandProjected OperandReentry.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  FlowTailCallbacks GetterHistory OperandHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

Section Binding.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_operands ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation lifted := (extended_api (Aux:=list nat) access_api).
  Local Notation call_field := (λ x name, call m 3 [x;name]).
  Local Notation service := (tail_service (λ v : world, access_plan (erase v))).
  Local Notation frames := (flow_participant lifted no_bits operand_bodies).
  Local Notation host := (participant_sum frames service).
  Local Notation choose := (method_select (Aux:=list nat) operand_dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7)).
  Local Notation native := (methods ptr syms log_hold fail).
  Definition operand_binding := replace_calls lifted (call m).
  Definition mixed_sample := request_api operand_binding active_sample.

  Lemma project_operands :
    projects_calls erase (installed syms) operand_calls (call m).
  Proof.
    intros f xs v r t Hrun Hv.
    destruct (project_generated_host operand_dispatch access_api no_bits operand_bodies
      access_plan 7 ptr syms log_hold operand_unary (λ _ _,eq_refl) f xs v r t Hrun Hv)
      as [Hhigh Hstable]. split; first done. by eapply stable_table.
  Qed.

  (* The getter can mutate publicly visible state. A private retain
     history and the allocated C locals stay outside the prediction. *)
  Theorem compiled_prediction :
    sound_prediction twice twice_probe (request_api operand_binding)
      active_sample (ProjectPrediction.related erase (installed syms) eq).
  Proof. exact (projected_profile operand_binding erase (installed syms) project_operands _). Qed.

  Theorem sample_execution abort v r t :
    call m 10 (sample_args abort) v r t <->
      flow_execution sample_source mixed_sample no_bits (sample_args abort) v r t.
  Proof.
    rewrite (call_selected m 10 (sample_args abort) v (PythonFrame (inl Sample)) eq_refl)
      (executed_flow_member lifted no_bits operand_bodies host
        (left_member frames service) choose native Sample).
    exact (access_execution operand_binding no_bits call_field 0 3
      (λ _ _ _ _ _, iff_refl _) sample_source (sample_args abort) v r t eq_refl).
  Qed.
End Binding.
