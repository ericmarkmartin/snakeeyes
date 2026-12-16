From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack Interop.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionFrame
  ExpressionEffects ExpressionExact GetterHeap ManagerMethod Statements StatementSlots
  StatementFinally StatementRaise StatementTrace ShadowProgram ShadowEffects
  RescueProgram RescueResult RaiseProgram.

Local Open Scope nat_scope.

Lemma active_raise_at {W Id} (missing : inactive_service W Id) s xs w e :
  visible_handler s = Some e ->
  transition_at (bare_raise missing s xs) w (xs,Raised e) w.
Proof. intros He out t. by apply raise_same. Qed.

Lemma retry_active reject e x :
  visible_handler (exit_stack (push_frame (Some e) outer_scope) (retry_reply reject e x)) =
    Some (retried_error reject e).
Proof. by destruct reject. Qed.

Lemma retry_reraised fails reject e x :
  transition_at (rescue_terms fails (push_frame (Some e) outer_scope)
    reraise_tail (rescue_slots reject x))
    Replaced (rescue_slots reject x,Raised (retried_error reject e)) Replaced.
Proof.
  unfold rescue_terms, reraise_tail. rewrite evaluate_finally.
  apply (finally_at OverrideExit _ _ _ _ (rescue_slots reject x) (retry_reply reject e x)
    Replaced (rescue_slots reject x,Raised (retried_error reject e)) Replaced).
  - apply retry_at.
  - apply active_raise_at, retry_active.
Qed.

Theorem reraise_exact fails reject w :
  transition_at (reraise_action fails reject) w (reraise_result fails reject w) Replaced.
Proof.
  have H := protected_exact fails reject w.
  destruct w as [[]|].
  - eapply recovered_at with (e:=11) (ys:=rescue_args reject) (u:=Replaced);
      [done|apply retry_reraised].
  - by apply returned_at.
  - eapply recovered_at with (e:=13) (ys:=rescue_slots reject (if fails then 13 else 6))
      (u:=Replaced); [done|apply retry_reraised].
Qed.

Local Notation sem s :=
  (evaluate_statement_with (shadow_effective false) (shadow_models false)
    shadow_table bare_service s bare_names).

Lemma bare_body_exact s x e :
  visible_handler s = Some e ->
  transition_at (sem s bare_body [x;8]) Replaced ([x;8],Raised e) Replaced.
Proof.
  intros Hv. unfold bare_body. rewrite evaluate_finally_with.
  apply (finally_at OverrideExit _ _ _ _ [x;8] (Returned x) Replaced ([x;8],Raised e) Replaced).
  - apply finished_at.
    eapply exact_call with (f:=8) (mid:=Replaced) (xs:=[x]) (ready:=Replaced).
    + by apply exact_local.
    + eapply exact_cons; [by apply exact_local|apply exact_no_args].
    + apply shadow_echo_call.
  - by apply active_raise_at.
Qed.

Theorem bare_exact empty :
  transition_at (bare_action empty) Replaced (bare_result empty) Replaced.
Proof.
  destruct empty; last by apply bare_body_exact.
  eapply recovered_at with (e:=16) (ys:=[6;8]) (u:=Replaced).
  - intros out t. split.
    + by intros (e & [-> ->] & ->).
    + intros [-> ->]. by exists 16.
  - by apply bare_body_exact.
Qed.
