From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack ContextManager
  Interop NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionEffects ExpressionExact FrameControl StackProgram GetterHeap ManagerMethod
  ManagerTrace ManagerReductions StatementTrace ShadowProgram ShadowEffects ShadowResult
  RescueProgram.

Local Open Scope nat_scope.

Lemma saved_on_return fails :
  effect_at (leave_context (shadow_model fails) 5 (Returned 2))
    Replaced (Returned (Completed 2)) Replaced.
Proof.
  have Hcall : effect_at (invoke_exit (shadow_model fails) 5
      (exit_args (shadow_model fails) Replaced (Returned 2))) Replaced (Returned 12) Replaced.
  { intros r u. transitivity (call (shadow_calls fails outer_scope) 8 [12] Replaced r u).
    - apply (saved_method shadow_dispatch (shadow_api fails)
        (callbacks (reject_call (scoped_error outer_scope))) 12 12 12 Replaced eq_refl).
    - apply shadow_echo_call. }
  intros r u. rewrite (leaving_at _ _ _ _ _ _ Hcall).
  change (r = Returned (Completed 2) ∧ (∃ m, m = Replaced ∧ u = m) <->
    r = Returned (Completed 2) ∧ u = Replaced). naive_solver.
Qed.

(* The failing callback observes the freshly pushed exception. This
   can differ from the enclosing handler even if x was not changed. *)
Lemma retry_call_at fails reject e x :
  effect_at (call (shadow_calls fails (push_frame (Some e) outer_scope))
    (rescue_callee reject) [x]) Replaced (retry_reply reject e x) Replaced.
Proof.
  destruct reject; last apply shadow_echo_call.
  set t := push_frame (Some e) outer_scope.
  have Hsel : resolve (shadow_calls fails t) (rescue_callee true) [x] Replaced = OtherEntry by done.
  intros r u. rewrite (call_selected _ _ _ _ _ Hsel).
  apply (native_external_run shadow_dispatch (frame_participant (shadow_api fails) manager_bodies)
    (reject_call (scoped_error t))).
Qed.

Lemma retry_at fails reject e x :
  transition_at (rescue_terms fails (push_frame (Some e) outer_scope) rescue_handler
    (rescue_slots reject x))
    Replaced (rescue_slots reject x,retry_reply reject e x) Replaced.
Proof.
  apply finished_at. eapply exact_call with (f:=rescue_callee reject)
    (mid:=Replaced) (xs:=[x]) (ready:=Replaced).
  - by apply exact_local.
  - eapply exact_cons; [by apply exact_local|apply exact_no_args].
  - apply retry_call_at.
Qed.

Lemma protected_exact fails reject w :
  transition_at (rescue_terms fails outer_scope rescue_body (rescue_args reject))
    w (protected_result fails reject w) Replaced.
Proof.
  destruct w as [[]|].
  - apply scope_failure_at.
    eapply chain_success_at with (value:=2) (mid:=Installed true).
    + by apply reading_manager.
    + apply shadow_abort.
  - apply (scope_completed_at (shadow_model fails) _ _ (Some 1) _ (rescue_args reject)
      (Installed false) 5 2 Replaced (2::rescue_args reject) (Returned 2) Replaced
      (Returned (Completed 2)) Replaced (2::rescue_args reject,Returned 2) Replaced).
    + eapply chain_success_at with (value:=2) (mid:=Installed false).
      * by apply reading_manager.
      * apply shadow_first.
    + by apply shadow_return.
    + apply saved_on_return.
    + by intros.
  - destruct fails.
    + apply scope_failure_at.
      eapply chain_success_at with (value:=2) (mid:=Replaced).
      * by apply reading_manager.
      * exact (shadow_second true).
    + apply (scope_completed_at (shadow_model false) _ _ (Some 1) _ (rescue_args reject)
        Replaced 14 6 Replaced (6::rescue_args reject) (Returned 6) Replaced
        (Raised 13) Replaced (6::rescue_args reject,Raised 13) Replaced).
      * eapply chain_success_at with (value:=2) (mid:=Replaced).
        -- by apply reading_manager.
        -- exact (shadow_second false).
      * by apply shadow_return.
      * apply shadow_reject.
      * by intros.
Qed.

Theorem rescue_exact fails reject w :
  transition_at (rescue_action fails reject) w (rescue_result fails reject w) Replaced.
Proof.
  have H := protected_exact fails reject w.
  destruct w as [[]|].
  - eapply recovered_at with (e:=11) (ys:=rescue_args reject) (u:=Replaced);
      [done|apply retry_at].
  - by apply returned_at.
  - eapply recovered_at with (e:=13) (ys:=rescue_slots reject (if fails then 13 else 6))
      (u:=Replaced); [done|apply retry_at].
Qed.
