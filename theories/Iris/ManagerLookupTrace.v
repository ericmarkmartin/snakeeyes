From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace Allocation.
From SnakeEyes.Runtime Require Import Methods.

Section Lookup.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation model := (script_model policy script).
  Local Notation resource := (trace_resources policy script γ η).
  Local Notation trace := (manager_trace policy script γ η ρ).
  Local Notation receipt := (with_return (@Some Id)).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (s : handler_stack Id)
    (err : option Id) (x : Id).
  Local Notation plan_binding := (bind_manager_plan policy γ ρ).
  Local Notation lookup := (lookup_manager policy γ ρ).

  Lemma trace_add_method s h rs f x :
    live h f -> live h x -> trace s h rs None -∗
    run (make_bound_method policy γ) (f,x) (λ out,
      ⌜out = Returned (wrapper_id h)⌝ ∗ root γ (wrapper_id h) ∗
      trace s (add_wrapper policy h f x) (rs ⊎ {[+ wrapper_id h +]}) None)%I.
  Proof.
    iIntros (Hf Hx) "(Hs & Hv & Hc & Hr & Hall & Hsupport & %Hvalid)".
    destruct Hvalid as [Hcls Hne].
    iExists h, rs. iFrame "Hs". iSplit; first done.
    iIntros "Hs Hm Hd". iSplit; first done. iFrame "Hm Hs Hv Hc Hr Hsupport". iSplitL.
    - rewrite /group_facts /add_wrapper /records omap_insert /= big_sepM_insert;
        first by iFrame.
      by rewrite lookup_omap wrapper_fresh.
    - iPureIntro. split; last done. apply fresh_class_preserved; [apply wrapper_fresh|done].
  Qed.

  Lemma trace_plan s h rs plan :
    plan_live h plan -> trace s h rs None -∗ run plan_binding plan (λ out,
      ∃ after, ⌜bind_plan policy plan h out after⌝ ∗ returned_ref (root γ) out ∗
      trace s after (receipt rs out) (pending_error out))%I.
  Proof.
    iIntros (Hlive) "Hw". destruct plan as [e|f|f x].
    - iDestruct "Hw" as "(Hs & He & Hrest)".
      iApply (run_install γ ρ h rs e _ Hlive with "Hs He").
      iIntros "Hs He". iExists h. by iFrame.
    - iDestruct "Hw" as "[Hs Hrest]".
      iApply (run_pin γ h rs f _ Hlive with "Hs"). iIntros "Hs Hf".
      iExists h. by iFrame.
    - iPoseProof (trace_add_method s h rs f x (proj1 Hlive) (proj2 Hlive) with "Hw") as "H".
      iApply (run_wand (make_bound_method policy γ) with "H").
      iIntros (out) "(-> & Hm & Hw)". iExists (add_wrapper policy h f x). by iFrame.
  Qed.

  Lemma trace_lookup s h rs which x :
    root γ x -∗ trace s h rs None -∗ run lookup (which,x) (λ out,
      ∃ after, ⌜bind_method model which x h out after⌝ ∗ root γ x ∗
        returned_ref (root γ) out ∗ trace s after (receipt rs out) (pending_error out))%I.
  Proof.
    iIntros "Hx Hw".
    iAssert ⌜∃ plan, manager_probe policy h (which,x) = Some plan ∧ plan_live h plan⌝%I
      as %(plan & Hp & Hlive).
    { iPoseProof (trace_as_public with "Hw") as "Hw".
      iApply (classify_method policy γ η ρ (script_resources script γ) s h which x
        with "Hx Hw"). }
    iApply (counted_read γ ρ id (resource s) (manager_probe policy) h rs None (which,x)
      plan _ Hp with "Hw"). iIntros "Hw".
    iPoseProof (trace_plan _ _ _ plan Hlive with "Hw") as "H".
    iApply (run_wand plan_binding with "H").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hr Hw]".
    iExists after. iFrame. iPureIntro.
    by apply (manager_probe_exact policy (script_enter policy script) (script_exit policy script)
      (script_test script) h which x plan out after Hp).
  Qed.
End Lookup.
