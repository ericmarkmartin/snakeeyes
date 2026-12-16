From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects Block FrameSteps FlowControl
  StackProgram ParticipantSum TailService HeldCalls HeldLower HeldRefinement HeldForecast
  HeldSource HeldAliases GetterHeap GetterProgram OperandProgram OperandOutcome.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerBounds OperandHistory OperandProjection HeldBound.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.
Local Notation obj := EchoPlan.value.

Section Alias.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_operands ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation invoke := (call m).
  Local Notation lifted := (extended_api (Aux:=list nat) access_api).
  Local Notation choose := (method_select (Aux:=list nat) operand_dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7)).
  Local Notation frames := (flow_participant lifted no_bits operand_bodies).
  Local Notation requests := (tail_service (λ v : world, access_plan (erase v))).
  Local Notation host := (participant_sum frames requests).
  Local Notation api := (operand_binding ptr syms).

  Lemma echo_returned x w log :
    call_bound syms (invoke 8 [x]) (w,log) 1 (Returned x) (w,x::log).
  Proof. by apply (bound_echo choose host ptr syms log_hold fail). Qed.

  Lemma second_returned self w log :
    call_bound syms (invoke (obj self) [obj self]) (w,log)
      (if self then 1 else 0) (EchoPlan.result self)
      (w,if self then 8::log else log).
  Proof.
    destruct self; first apply echo_returned.
    apply bound_local. intros σ r [[u next] τ].
    rewrite (call_selected m 2 [2] ((w,log),σ) OtherEntry eq_refl)
      (unavailable_run choose host ptr (method_entry ptr syms)
        (method_import ptr syms log_hold) fail).
    change ((((r = Raised 7 ∧ u = w) ∧ next = log) ∧ τ = σ) <->
      r = Raised 7 ∧ ((u,next),τ) = ((w,log),σ)). naive_solver.
  Qed.

  Theorem alias_history self w log :
    history syms (Held.execute invoke (obj self) (EchoPlan.calls self) []) (w,log) 1
      (EchoPlan.locals self,EchoPlan.result self) (w,EchoPlan.locals self ++ log).
  Proof.
    destruct self.
    - apply (bound_step syms invoke 8 8 [8] [(8,[8])] [] _ 1 (Returned 8) _ 1 _
        _ (echo_returned 8 w log)).
      exact (bound_last syms invoke 8 8 [8] [8] _ _ _ _ (second_returned true w (8::log))).
    - apply (bound_step syms invoke 2 8 [2] [(2,[2])] [] _ 1 (Returned 2) _ 0 _
        _ (echo_returned 2 w log)).
      exact (bound_last syms invoke 2 2 [2] [2] _ _ _ _ (second_returned false w (2::log))).
  Qed.

  Theorem alias_projection self w log σ :
    linked syms σ -> capacity σ 1 ->
    represents_calls erase operand_calls invoke (EchoPlan.calls self) ((w,log),σ).
  Proof.
    intros Hlink Hspace.
    refine (bounded_requests syms fst operand_calls invoke 1 _ _ _ _ Hlink Hspace).
    constructor.
    - intros [u saved]. exists 1,(Returned (obj self)),(u,obj self::saved).
      split; first done. split; [apply operand_echo|apply echo_returned].
    - constructor; last done. intros [u saved].
      exists (if self then 1 else 0),(EchoPlan.result self),
        (u,if self then 8::saved else saved).
      split; first by destruct self; lia.
      split; [apply EchoPlan.second|apply second_returned].
  Qed.

  Theorem alias_source self mode w log σ post :
    linked syms σ -> capacity σ 1 ->
    evaluate_block api mode Masked.source (EchoPlan.args self) ((w,log),σ)
      (λ r t, post r (erase t)) <->
    post (tagged_exit ObjectValue (EchoPlan.result self)) w.
  Proof.
    intros Hlink Hspace.
    rewrite -(EchoPlan.observed self mode w post).
    exact (iff_sym (prepared_refinement erase (installed syms) operand_effective api _ _
      EchoPlan.checked (project_operands ptr syms) _ _ _ _ _ ((w,log),σ) post
      Hlink I (EchoPlan.prepared self) (alias_projection self w log σ Hlink Hspace))).
  Qed.
End Alias.
