From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace
  Lookup HookOverride Interop NativeExamples.
From SnakeEyes.Iris Require Import Ownership HookOverride.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionRuns ExpressionProgress ExpressionOwnership
  ExpressionTyping ExpressionSafety ExpressionGraph ExpressionHook ExpressionHookOwnership
  ExpressionHookSafety ExpressionCalls ExpressionEcho ExpressionFrame ExpressionNest ExpressionRelay.

(* Object 10 is relay, 11 is its Python argument, 12 is the latter's
   code object. The closed-over receiver occupies a constant slot. *)
Definition read_body : expression_body string nat :=
  Body 12 [] (Pools [2] [(6,field_key)])
    (Expr.Return (Expr.GetAttr (Expr.Constant 0) (Expr.NameLiteral 0))).
Definition read_code := [LoadConstant 0; LoadNameLiteral 0; LookupAttribute].
Lemma compile_read : lower_frame read_body [] = Some read_code.
Proof. reflexivity. Qed.

Definition read_identify (x : nat) (_ : hook_world) : destination unit callback :=
  match x with 10 => NativeEntry Relay | 11 => PythonFrame tt | _ => OtherEntry end.
Definition read_execute model (_ : unit) (_ : nat) xs :=
  frame_execution read_body (field_api model) xs.
Definition read_registry model :=
  registry read_identify (read_execute model) (λ _ _, impossible_effect).
Definition relay_api model :=
  ExpressionRuntime (λ _, impossible_effect) (dynamic_attribute model (λ _,7))
    (call (read_registry model)) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).

Local Notation table := (Pools (Id:=nat) [] []).
Local Notation inputs := (caller_inputs 10 11).
Local Notation reserve := (hook_roots ⊎ {[+ 12 +]}).
Local Notation saved := (reserve ⊎ list_to_set_disj [12;11;10;10;11]).

Section Run.
  Variable model : lookup_model hook_world nat unit.
  Variable out : api_result nat unit.
  Variable after : hook_world.
  Local Notation action := (frame_execution read_body (field_api model) []).
  Local Notation result := (name_exception (λ _ : unit, 7) out).
  Local Notation answer := (field_answer out after).
  Local Notation machine := (expression_machine (relay_api model) table inputs).

  Lemma read_source mode post :
    effect_at (get model Attribute 2 6) hook_start out after ->
    evaluate_return (field_api model) (body_pool read_body) (body_locals read_body []) mode
      (body_statement read_body) hook_start post <-> post (field_result out) after.
  Proof.
    intros Hstep. cbn [read_body body_statement evaluate_return evaluate followed].
    rewrite /= !observe_success.
    have Hlookup := lift_value_at ObjectValue _ _ _ _
      (dynamic_attribute_at model (λ _,7) 2 6 hook_start out after Hstep).
    rewrite (observe_at _ _ _ _ _ _ _ Hlookup). by destruct out.
  Qed.

  Lemma read_execution :
    effect_at (get model Attribute 2 6) hook_start out after ->
    effect_at action hook_start result after.
  Proof.
    intros Hstep r next. rewrite (frame_execution_source _ _ _ _ _ _ _ compile_read).
    rewrite (read_source _ _ Hstep).
    unfold field_result. destruct out, r; simpl; split; intros [? ?]; simplify_eq; done.
  Qed.

  Lemma relay_trace r next :
    (∃ k, language.nsteps (Λ:=machine) k ([Evaluating [] caller_code],(hook_start,None)) []
      ([Complete (tagged_exit ObjectValue r)],(next,pending r))) <->
    action hook_start r next.
  Proof.
    exact (relay_exit read_identify (read_execute model) (λ _ _, impossible_effect)
      (relay_api model) eq_refl 10 11 hook_start tt r next eq_refl eq_refl).
  Qed.

  Section Typed.
    Context `{!objectsG Σ nat}.
    Local Notation policy := (field_policy (Σ:=Σ)).
    Hypothesis Hstep : field_transition (Σ:=Σ) model hook_start out after.

    Lemma type_read_frame γ :
      expression_typed (field_api model) (body_pool read_body) [] γ field_heap
        (policy saved γ) answer [] read_code hook_start.
    Proof.
      eapply type_constant with (x:=2); first done.
      eapply type_name with (x:=6) (key:=field_key); first done.
      eapply type_field; [|exact Hstep| | |]; first done.
      - rewrite /hook_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton
          ?gmultiset_elem_of_empty. naive_solver.
      - change (4 ∉ [2;6]). set_solver.
      - destruct out; first constructor. all: by split.
    Qed.

    Lemma type_hook_relay γ :
      expression_typed (relay_api model) table inputs γ field_heap
        (policy reserve γ) answer [] caller_code hook_start.
    Proof.
      apply (type_relay read_identify (read_execute model) (λ _ _, impossible_effect)
        (relay_api model) (field_api model) read_body γ field_heap
        (policy reserve γ) (policy saved γ) eq_refl 10 11 tt emp%I read_code
        hook_start answer); [done|done|by intros| |exact compile_read| |by apply type_read_frame| |].
      - apply suspend_tracing.
      - change (Forall (live (field_heap hook_start)) [12;2;6]).
        constructor; [by exists hook_object|]. constructor; [by exists hook_subject|].
        constructor; [by exists hook_object|done].
      - intros r w [-> _]. by exists result.
      - intros r w Hr. by apply (read_execution (proj1 Hstep)) in Hr as [-> ->].
    Qed.
  End Typed.

  Definition relay_observation :=
    adequate (Λ:=machine) NotStuck (Evaluating [] caller_code) (hook_start,None)
      (expression_exit table field_heap answer inputs) ∧
    (∀ r next, (∃ k, language.nsteps (Λ:=machine) k
      ([Evaluating [] caller_code],(hook_start,None)) []
      ([Complete (tagged_exit ObjectValue r)],(next,pending r))) <->
      r = result ∧ next = after).

  Theorem verified_relay :
    field_transition (Σ:=field_resources) model hook_start out after ->
    relay_observation.
  Proof.
    intros Hstep. split.
    - apply (expression_safe _ _ _ _ field_resources).
      iMod (tracing_start field_heap reserve old_descriptor (input_roots table inputs)
        hook_start with "[]") as (γ) "H".
      + apply hook_closed.
      + intros x. rewrite gmultiset_elem_of_disj_union. intros [Hx|Hx].
        * rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton in Hx.
          destruct Hx as [Hx| ->]; [by apply hook_rooted|by exists hook_object].
        * rewrite elem_of_list_to_set_disj in Hx. change (x ∈ [10;11]) in Hx.
          rewrite !elem_of_cons elem_of_nil in Hx. destruct Hx as [->|[->|[]]]; by exists hook_object.
      + iIntros (γ) "_". by iModIntro.
      + iModIntro. iExists γ, _. iFrame. iPureIntro. by apply type_hook_relay.
    - intros r next. rewrite relay_trace. by apply read_execution, Hstep.
  Qed.
End Run.

Example relay_mutates_and_returns :
  relay_observation switching_lookup (Returned 6) hook_first.
Proof. apply verified_relay, field_initial_transition. Qed.

Example relay_mutates_and_raises :
  relay_observation propagate_lookup (Raised tt) hook_failed.
Proof. apply verified_relay, field_error_transition. Qed.
