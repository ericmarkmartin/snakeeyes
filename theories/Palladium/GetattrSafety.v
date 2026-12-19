From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result.
From SnakeEyes.Iris Require Import Ownership RootList Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine
  ExpressionFrame ExpressionOwnership ExpressionBoundary ExpressionTyping ExpressionSafety
  ExpressionGraph FrameTrace SavedGlobalModel SavedGlobalGraph SavedGlobalSupport SavedGlobalProgram
  GetattrModel GetattrCases GetattrTyping.

Import AttrSite AttrCaller.

Definition attr_resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Definition attr_safe entry inputs ops w answer :=
  adequate (Λ := expression_machine entry target_table inputs) NotStuck
    (Evaluating [] ops) (w,None)
    (expression_exit target_table binding_heap (attr_result answer) inputs).

(* Object 10 retains the running code and its co_names tuple. The
   caller also keeps one root per input slot and code-table entry. *)
Lemma attr_graph_post entry inputs ops w post :
  Forall (live (binding_heap w)) (input_roots target_table inputs) ->
  (∀ γ, expression_typed entry target_table inputs γ binding_heap
    (private_roots (global_extra (Σ := attr_resources) γ)) post
    [] ops w) ->
  adequate (Λ:=expression_machine entry target_table inputs) NotStuck
    (Evaluating [] ops) (w,None)
    (expression_exit target_table binding_heap post inputs).
Proof.
  intros Hlive Htyped. apply (expression_safe _ _ _ _ attr_resources).
  iMod (bootstrap_graph (binding_heap w)
    (list_to_set_disj (10 :: input_roots target_table inputs)) (binding_closed w))
    as (γ) "([Hs Hfacts] & _ & Hroots)".
  { intros y Hy. rewrite elem_of_list_to_set_disj elem_of_cons in Hy.
    destruct Hy as [->|Hin]; first by exists (global_plain [9;11]).
    rewrite Forall_forall in Hlive. by apply Hlive. }
  iEval (rewrite roots_from_multiset list_roots_cons) in "Hroots".
  iDestruct "Hroots" as "[_ Hheld]".
  iModIntro. iExists γ, (private_roots (global_extra γ)). iSplitL.
  - iApply (recover_ledger with "Hs [Hfacts] Hheld").
    by rewrite /global_extra /frame_facts; iFrame.
  - iPureIntro. apply Htyped.
Qed.

Lemma attr_graph_safe entry inputs ops w answer :
  Forall (live (binding_heap w)) (input_roots target_table inputs) ->
  (∀ γ, expression_typed entry target_table inputs γ binding_heap
    (private_roots (global_extra (Σ := attr_resources) γ)) (attr_result answer)
    [] ops w) ->
  attr_safe entry inputs ops w answer.
Proof. apply (attr_graph_post entry inputs ops w (attr_result answer)). Qed.

(* A terminating run exists by AttrCaller.executed. Safety covers
   every runtime outcome and the aliasing of the input and result,
   including an exception in the name expression. *)
Theorem getattr_safe valid w :
  attr_safe (fast valid) (body_inputs args) code w (reply valid w).
Proof.
  apply attr_graph_safe; last by intros; apply attr_fast_typed.
  constructor; first by exists (global_plain []).
  constructor; first by exists global_receiver.
  constructor; [by exists (global_plain [4;11])|done].
Qed.
