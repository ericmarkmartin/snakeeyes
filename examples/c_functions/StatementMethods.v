From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionProduct ExpressionFrame
  FrameControl StackProgram PrivateExample GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps
  ManagerTrace ManagerReductions ManagerSimple ManagerStack ManagerProjection
  StatementSlots Statements StatementRecovery StatementCalls WithTail ShadowProgram RescueProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerCallbacks ManagerBounds ManagerRetains ManagerReduction ManagerHistory
  StatementBindings StatementHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition opened_reply fails w :=
  match shadow_reply fails w with
  | Returned v => Returned (bound_exit w,v)
  | Raised e => Raised e
  end.

Section Calls.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable fails : bool.
  Local Notation api := (local_expressions ptr syms fails).
  Local Notation lifted := (extended_api (Aux:=list nat) (shadow_api fails)).
  Local Notation choose := (method_select (Aux:=list nat) shadow_dispatch).
  Local Notation fail t := (extended_fallback (Aux:=list nat)
    (reject_call (W:=access_state) (scoped_error t))).
  Local Notation host := (frame_participant lifted manager_bodies).
  Local Notation native t := (methods ptr syms log_hold (fail t)).
  Local Notation direct t := (stack_semantics (mixed choose host (native t))).
  Local Notation p := (local_methods ptr syms fails).
  Local Notation invoke t := (call (stack_semantics (p t))).
  Local Notation model := (local_context ptr syms fails outer_scope).
  Local Notation history := (ManagerBounds.history syms).

  Lemma echo_history t x log :
    history (invoke t 8 [x]) (Replaced,log) 1 (Returned x) (Replaced,x::log).
  Proof.
    apply (history_redirect _ _ (call (direct t) 8 [x]) _ (Replaced,log)).
    - intros σ r u. by rewrite local_method_runs.
    - by apply (bound_echo choose host ptr syms log_hold (fail t)).
  Qed.

  Lemma rejection_history t xs log :
    history (invoke t 14 xs) (Replaced,log) 0 (Raised (scoped_error t)) (Replaced,log).
  Proof.
    apply history_local. intros σ r [[u hist] τ].
    have Hsel : choose 14 xs ((Replaced,log),σ) = OtherEntry by done.
    rewrite local_method_runs (call_selected (direct t) _ _ _ _ Hsel)
      (unavailable_run choose host ptr (method_entry ptr syms)
        (method_import ptr syms log_hold) (fail t)).
    unfold extended_fallback, extend_effect, reject_call. cbn [fst snd]. naive_solver.
  Qed.

  Lemma setup_method w log σ :
    effect_at (invoke outer_scope 3 []) ((w,log),σ) (shadow_reply fails w) ((Replaced,log),σ).
  Proof.
    intros r u. rewrite local_method_runs.
    exact (value_method choose lifted (native outer_scope) ((w,log),σ) _ ((Replaced,log),σ)
      eq_refl (extend_effect_at _ _ _ _ σ
        (extend_effect_at _ _ _ _ log (entry_effect_with (shadow_reply fails) w))) r u).
  Qed.

  Lemma bind_locals w log σ :
    effect_at (enter_context model 2) ((w,log),σ) (opened_reply fails w) ((Replaced,log),σ).
  Proof.
    have Hd : no_binding_needed (native_manager fails).
    { apply overlay_direct. exact direct_special. }
    have Hbind := direct_binding_exact (native_manager fails) p outer_scope Hd.
    have Hcapture : effect_at (capture model 2) ((w,log),σ)
        (Returned (3,bound_exit w)) ((w,log),σ).
    { eapply (capture_at model 2 _ _ _ ((w,log),σ) ((w,log),σ)).
      - intros r u. by rewrite Hbind.
      - intros r u. by rewrite Hbind.
      - done. }
    have Hentry := setup_method w log σ.
    unfold opened_reply. destruct (shadow_reply fails w) as [x|e].
    - exact (enter_success_at model 2 3 (bound_exit w) _ _ _ _ Hcapture Hentry).
    - exact (enter_error_at model 2 3 (bound_exit w) _ _ _ _ _ Hcapture Hentry (λ _,iff_refl _)).
  Qed.

  Lemma opening_at names xs w log σ :
    fetch "manager" (zip names (body_inputs xs)) = Some (ObjectValue 2) ->
    effect_at (chain (statement_expression (api outer_scope) shadow_table names
        (Expr.Return (Expr.Local "manager")) xs) (enter_context model))
      ((w,log),σ) (opened_reply fails w) ((Replaced,log),σ).
  Proof.
    intros Hx. eapply chain_success_at with (value:=2) (mid:=((w,log),σ)).
    - by apply loaded_local.
    - apply bind_locals.
  Qed.

  Lemma saved_history w t cls x tb log :
    history (invoke t (bound_exit w) [cls;x;tb]) (Replaced,log)
      (slot_count (saved_enabled ExitSuppresses w))
      (native_response (saved_enabled ExitSuppresses w) t x)
      (Replaced,saved_log (saved_enabled ExitSuppresses w) x log).
  Proof.
    destruct w as [b|]; last apply rejection_history.
    apply (history_redirect _ _ (invoke t 8 [x]) _ (Replaced,log)).
    - intros σ r u. rewrite !local_method_runs.
      exact (saved_method choose lifted (native t) cls x tb _ eq_refl r u).
    - apply echo_history.
  Qed.

  Lemma local_cleanup saved (reason : api_result nat nat) reply v :
    effect_at (λ z, finish_exit model saved reason reply z) v
      (cleanup_answer ExitSuppresses reason reply) v.
  Proof.
    have H := manager_cleanup ptr syms ExitSuppresses saved reason reply v.
    unfold local_context, stack_context, native_manager, compiled_config in *.
    unfold finish_exit in *. cbn [drop_temporary test_exit_result finish_handling] in *.
    exact H.
  Qed.

  Lemma exit_history w (reason : api_result nat nat) log :
    history (leave_context model (bound_exit w) reason) (Replaced,log)
      (slot_count (saved_enabled ExitSuppresses w))
      (cleanup_answer ExitSuppresses reason (saved_response ExitSuppresses w reason))
      (Replaced,saved_log (saved_enabled ExitSuppresses w) (exit_arg reason) log).
  Proof.
    pose (run := λ v, invoke_exit model (bound_exit w) (exit_args model v reason) v).
    pose (finish := λ reply, finish_exit model (bound_exit w) reason reply).
    have Hreply : history run (Replaced,log) (slot_count (saved_enabled ExitSuppresses w))
      (saved_response ExitSuppresses w reason)
      (Replaced,saved_log (saved_enabled ExitSuppresses w) (exit_arg reason) log).
    { destruct reason as [a|e].
      - exact (saved_history w outer_scope 12 12 12 log).
      - exact (saved_history w (push_frame (Some e) outer_scope) 18 e 19 log). }
    rewrite -(Nat.max_0_r (slot_count _)).
    apply (history_compose syms run finish _ _ _ _ _ _ _ Hreply).
    apply history_local. intros σ. apply local_cleanup.
  Qed.
End Calls.
