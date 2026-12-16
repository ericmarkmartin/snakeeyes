From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ContextManager
  ExceptionStack Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap
  ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Lockstep SequentialWP TokenAdequacy
  ExpressionGraph HandlerAssets Phases PhaseRuns ManagerStack ManagerAssets ManagerSafety
  GetterHeap ManagerHeap ManagerMethod ManagerMethodTyping ManagerMethodSafety
  ManagerOutcome SuppressionWP SuppressionResult.

Local Notation start := (Installed false).
Local Notation active := (manager_heap Replaced).
Local Notation outer := (2 :: handled_ids outer_scope).
Local Notation machine c := (sequential_language (job_machine (two_activations c))).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].

Definition twice_post c (r : bool * api_result (completion nat) nat) σ :=
  r = twice_result c ∧ σ = (Replaced,pending r.2) ∧
  heap_closed active ∧ Forall (live active)
    (manager_output r.2 ++ (if r.1 then [] else [2]) ++ outer).

(* One allocation of the object graph and handler state. The two
   reserved manager roots and the caller's reference all point at 2.
   The suppressed branch reuses the world and exact restored scope. *)
Theorem two_activations_safe c :
  adequate (Λ:=machine c) NotStuck (job_start (two_activations c))
    (start,None) (twice_post c).
Proof.
  apply (token_adequacy (machine c) resources).
  iIntros (Hinv δ) "Ht". iApply (sequential_update _ δ).
  iMod (bootstrap_graph (manager_heap start) (list_to_set_disj (2 :: 2 :: outer))
    (manager_closed start)) as (γ) "([Hs Hfacts] & _ & Hroots)".
  { have Hlive : Forall (live (manager_heap start)) (2 :: 2 :: outer)
      by apply check_roots_exact; vm_compute.
    intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
    rewrite Forall_forall in Hlive. by apply Hlive. }
  iEval (rewrite roots_from_multiset !list_roots_cons) in "Hroots".
  iDestruct "Hroots" as "(Hfirst & Hsecond & Hx & Houter)".
  iMod (scope_control outer_scope) as (η) "Hc".
  iPoseProof (manager_method_link c γ η δ) as "#Hlink".
  iPoseProof (wp_two_blocks δ
    (stack_context (manager_program_at c) outer_scope (manager_config c))
    (managed_runtime γ η δ manager_heap (λ u, manager_extra γ u None) outer_scope)
    (root γ) (root γ) (stack_block (manager_program_at c) outer_scope 7)
    (stack_block (manager_program_at c) outer_scope 7) (with_methods c) (with_methods c)
    2 2 start with "Hlink Hlink Hfirst Hsecond [Ht Hs Hfacts Hc Houter]") as "Hrun".
  { iSplitR "Hc Houter"; first by iFrame.
    iFrame "Hc". by iApply scope_refs. }
  iModIntro. iApply (sequential_wand with "Hrun").
  iIntros ([more r]) "H". iDestruct "H" as (u Hrun) "(Hout & [(Ht & Hg & _) [_ Houter]] & Hreserved)".
  apply (twice_effect c) in Hrun as [Hresult ->].
  iDestruct "Hg" as (rs) "[Hs Herr]".
  iDestruct (store_closed with "Hs") as %Hclosed.
  iDestruct (list_roots_live _ _ _ (manager_output r ++ (if more then [] else [2]) ++ outer)
    with "Hs [Hout Herr Hx Hreserved Houter]") as %Hrefs.
  { iEval (rewrite scope_refs) in "Houter". rewrite !list_roots_app list_roots_cons.
    iFrame "Hx Houter". iSplitR "Hreserved".
    - destruct r as [[a|]|e];
        rewrite /manager_output /list_roots /= ?big_sepL_singleton ?big_sepL_nil; iFrame; done.
    - destruct more; rewrite /list_roots /= ?big_sepL_singleton ?big_sepL_nil; iFrame; done. }
  iExists (Replaced,pending r). iFrame "Ht". done.
Qed.

Theorem two_activations_verified c :
  job_finishes (two_activations c) (start,None) (twice_result c)
    (Replaced,pending (twice_result c).2) ∧
  adequate (Λ:=machine c) NotStuck (job_start (two_activations c))
    (start,None) (twice_post c).
Proof. split; [by apply twice_exact|apply two_activations_safe]. Qed.
