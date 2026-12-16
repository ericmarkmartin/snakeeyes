From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager Interop.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionEffects
  ExpressionCalls ExpressionExact ExpressionFrame WithSource StatementSlots Statements
  WithTail StatementTrace GetterHeap ManagerHeap ManagerMethod ShadowProgram ShadowEffects.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Local Notation api f := (shadow_effective f outer_scope).
Local Notation sem f := (evaluate_statement (shadow_effective f) (shadow_models f) shadow_table outer_scope).
Local Notation outer := ("x"::shadow_names).
Local Notation entered := [2;2;12;8].

Lemma shadow_return fails names xs x w :
  fetch "echo" (zip names (body_inputs xs)) = Some (ObjectValue 8) ->
  fetch "x" (zip names (body_inputs xs)) = Some (ObjectValue x) ->
  transition_at (sem fails names shadow_echo xs) w (xs,Returned x) w.
Proof.
  intros Hf Hx. apply finished_at.
  eapply exact_call with (f:=8) (mid:=w) (xs:=[x]) (ready:=w).
  - by apply exact_local.
  - eapply exact_cons; [by apply exact_local|apply exact_no_args].
  - apply shadow_echo_call.
Qed.

Lemma reading_manager fails names xs w :
  fetch "manager" (zip names (body_inputs xs)) = Some (ObjectValue 2) ->
  effect_at (statement_expression (api fails) shadow_table names
    (Expr.Return (Expr.Local "manager")) xs) w (Returned 2) w.
Proof. intros H. apply object_expression_at. by apply exact_local. Qed.

(* The same exception escapes the inner scope in both cases. Its
   local vector distinguishes failed entry from a failed exit. *)
Lemma inner_trace fails :
  transition_at (sem fails outer shadow_inner entered) Replaced
    (retained_value fails :: shadow_args,Raised 13) Replaced.
Proof.
  destruct fails.
  - apply scope_failure_at.
    eapply chain_success_at with (value:=2) (mid:=Replaced).
    + by apply reading_manager.
    + exact (shadow_second true).
  - apply (scope_completed_at (shadow_model false) _ _ (Some 0) _ entered
      Replaced 14 6 Replaced (6::entered) (Returned 6) Replaced
      (Raised 13) Replaced (6::entered,Raised 13) Replaced).
    + eapply chain_success_at with (value:=2) (mid:=Replaced).
      * by apply reading_manager.
      * exact (shadow_second false).
    + by apply shadow_return.
    + apply shadow_reject.
    + by intros.
Qed.

Lemma shadow_success fails :
  transition_at (shadow_action fails) (Installed false) (shadow_answer fails) Replaced.
Proof.
  apply (scope_completed_at (shadow_model fails) _ _ (Some 1) _ shadow_args
    (Installed false) 5 2 Replaced (retained_value fails::shadow_args)
    (Raised 13) Replaced (Returned Suppressed) Replaced
    (retained_value fails::shadow_args, Returned (retained_value fails)) Replaced).
  - eapply chain_success_at with (value:=2) (mid:=Installed false).
    + by apply reading_manager.
    + apply shadow_first.
  - apply inner_trace.
  - apply shadow_suppress.
  - by apply shadow_return.
Qed.

Definition shadow_result fails (abort : bool) :=
  if abort then (shadow_args, Raised 11) else shadow_answer fails.

Lemma shadow_exact fails abort :
  transition_at (shadow_action fails) (Installed abort) (shadow_result fails abort) Replaced.
Proof.
  destruct abort; last apply shadow_success.
  apply scope_failure_at. eapply chain_success_at with (value:=2) (mid:=Installed true).
  - by apply reading_manager.
  - apply shadow_abort.
Qed.
