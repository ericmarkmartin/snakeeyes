From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack Interop
  NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionEval
  ExpressionFrame ExpressionEffects ExpressionExact FrameControl StackProgram GetterHeap
  ManagerMethod ManagerTrace ManagerReductions Statements StatementTrace StatementSlots
  ShadowProgram ShadowEffects RescueProgram RescueResult FinallyProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* In particular a normal body runs cleanup in the enclosing handler.
   An exceptional body installs a fresh handler before cleanup. *)
Lemma cleanup_call fails reject s x :
  effect_at (call (shadow_calls fails s) (rescue_callee reject) [x])
    Replaced (dynamic_retry reject s x) Replaced.
Proof.
  destruct reject; last apply shadow_echo_call.
  have Hsel : resolve (shadow_calls fails s) (rescue_callee true) [x] Replaced = OtherEntry by done.
  intros r u. rewrite (call_selected _ _ _ _ _ Hsel).
  apply (native_external_run shadow_dispatch (frame_participant (shadow_api fails) manager_bodies)
    (reject_call (scoped_error s))).
Qed.

Lemma final_local_at fails s xs fn arg f x r :
  fetch fn (zip rescue_names (body_inputs xs)) = Some (ObjectValue f) ->
  fetch arg (zip rescue_names (body_inputs xs)) = Some (ObjectValue x) ->
  effect_at (call (shadow_calls fails s) f [x]) Replaced r Replaced ->
  transition_at (rescue_terms fails s (Stmt.End (return_call fn arg)) xs)
    Replaced (xs,r) Replaced.
Proof.
  intros Hf Hx H. apply finished_at.
  eapply exact_call with (f:=f) (mid:=Replaced) (xs:=[x]) (ready:=Replaced).
  - by apply exact_local.
  - eapply exact_cons; [by apply exact_local|apply exact_no_args].
  - exact H.
Qed.

Lemma cleanup_exact form fails reject s x :
  transition_at (rescue_terms fails s (Stmt.tail (final_clause form)) (rescue_slots reject x))
    Replaced (final_current form reject s x) Replaced.
Proof.
  destruct form.
  - exact (final_local_at fails s (rescue_slots reject x) "retry" "x" (rescue_callee reject) x _ eq_refl eq_refl
      (cleanup_call fails reject s x)).
  - exact (final_local_at fails s (rescue_slots reject x) "retry" "echo" (rescue_callee reject) 8 _ eq_refl eq_refl
      (cleanup_call fails reject s 8)).
  - destruct reject.
    + eapply recovered_at with (e:=scoped_error s) (ys:=rescue_slots true x) (u:=Replaced).
      * exact (final_local_at fails s (rescue_slots true x) "retry" "x" 14 x _ eq_refl eq_refl
          (cleanup_call fails true s x)).
      * exact (final_local_at fails (push_frame (Some (scoped_error s)) s) (rescue_slots true x)
          "echo" "x" 8 x _ eq_refl eq_refl (shadow_echo_call fails (push_frame (Some (scoped_error s)) s) x Replaced)).
    + apply returned_at.
      exact (final_local_at fails s (rescue_slots false x) "retry" "x" 8 x _ eq_refl eq_refl
        (cleanup_call fails false s x)).
Qed.

Theorem final_exact form fails reject w :
  transition_at (final_action form fails reject) w (final_result form fails reject w) Replaced.
Proof.
  have H := protected_exact fails reject w. rewrite protected_slots_exit in H.
  unfold final_action, final_source, rescue_terms. rewrite evaluate_finally.
  eapply finally_at with (ys:=rescue_slots reject (last_value fails w)) (mid:=Replaced).
  - exact H.
  - apply cleanup_exact.
Qed.
