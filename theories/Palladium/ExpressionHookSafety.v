From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Lookup HookOverride.
From SnakeEyes.Iris Require Import Ownership HookOverride.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionMachine
  ExpressionRuns ExpressionOwnership ExpressionTyping ExpressionSafety ExpressionGraph
  ExpressionHook ExpressionHookOwnership.

Definition field_resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state hook_world nat)].

Definition field_safe api inputs code post :=
  adequate (Λ := expression_machine api field_names inputs) NotStuck
    (Evaluating [] code) (hook_start,None) (expression_exit field_names field_heap post inputs).

(* Bootstrap once. Each caller picks the roots held by locals,
   the code table and the private interpreter state. *)
Lemma field_bootstrap api inputs code post reserve :
  rooted (field_heap hook_start) (reserve ⊎ list_to_set_disj (input_roots field_names inputs)) ->
  (∀ γ, expression_typed api field_names inputs γ field_heap
    (field_policy (Σ := field_resources) reserve γ) post [] code hook_start) ->
  field_safe api inputs code post.
Proof.
  intros Hroots Htyped. apply (expression_safe _ _ _ _ field_resources).
  iMod (tracing_start field_heap reserve old_descriptor (input_roots field_names inputs)
    hook_start with "[]") as (γ) "Hframe".
  - apply hook_closed.
  - exact Hroots.
  - iIntros (γ) "_". by iModIntro.
  - iModIntro. iExists γ, _. iFrame. iPureIntro. by apply Htyped.
Qed.

Definition field_answer out after (r : expression_result nat) (w : hook_world) :=
  r = field_result out ∧ w = after.

Section Typed.
  Context `{!objectsG Σ nat}.
  Variable model : lookup_model hook_world nat unit.
  Variable out : api_result nat unit.
  Variable after : hook_world.
  Local Notation reserve := ({[+ 5 +]} ⊎ {[+ 7 +]} : gmultiset nat).

  Lemma field_typed γ :
    field_transition (Σ := Σ) model hook_start out after ->
    expression_typed (field_api model) field_names field_locals.*2 γ field_heap
      (field_policy (Σ := Σ) reserve γ) (field_answer out after) [] field_code hook_start.
  Proof.
    intros Hknown. eapply type_local with (v := ObjectValue 2); first done.
    eapply type_name with (x := 6) (key := field_key); first done.
    eapply type_field; [|exact Hknown| | |]; first done.
    - rewrite gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver.
    - change (4 ∉ [6;2]). set_solver.
    - destruct out; first constructor. all: by split.
  Qed.
End Typed.

Theorem field_returns model out after :
  field_transition (Σ := field_resources) model hook_start out after ->
  field_safe (field_api model) field_locals.*2 field_code (field_answer out after).
Proof.
  intros Hstep. apply (field_bootstrap _ _ _ _ ({[+ 5 +]} ⊎ {[+ 7 +]})).
  - have Hroots : hook_roots = ({[+ 5 +]} ⊎ {[+ 7 +]}) ⊎ list_to_set_disj [6;2].
    { rewrite /hook_roots !list_to_set_disj_cons list_to_set_disj_nil. multiset_solver. }
    have Hr := hook_rooted. by rewrite Hroots in Hr.
  - intros γ. by apply field_typed.
Qed.

Example return_field_name :
  field_safe (field_api switching_lookup) field_locals.*2 field_code
    (field_answer (Returned 6) hook_first).
Proof. apply field_returns, field_initial_transition. Qed.

Example return_field_exception :
  field_safe (field_api propagate_lookup) field_locals.*2 field_code
    (field_answer (Raised tt) hook_failed).
Proof. apply field_returns, field_error_transition. Qed.

(* At the source level the postcondition mentions a separate live
   root for the result or pending error, as well as the name and
   receiver. Multiplicity is tracked by the stronger Iris WP. *)
Theorem return_field_safe model out after :
  field_transition (Σ := field_resources) model hook_start out after ->
  evaluate_return (field_api model) field_names field_locals Required field_program
    hook_start (λ r w, expression_exit field_names field_heap (field_answer out after)
      field_locals.*2 r (w,pending r)).
Proof.
  intros Hstep. apply (lower_return_safe _ _ _ _ _ compile_field).
  by apply field_returns.
Qed.
