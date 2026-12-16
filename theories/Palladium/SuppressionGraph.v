From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager
  ExceptionStack Tracing.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Collection Tracing
  GraphBootstrap ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Lockstep SequentialWP TokenAdequacy
  ExpressionGraph HandlerAssets Phases PhaseWP ManagerAssets ManagerSafety
  AfterSuppression SuppressionWP.

Section Graph.
  Context {W Slot : Type} `{Countable Id}.
  Local Notation result := (api_result (completion Id) Id).
  Variable model : context_model W Id Slot Id.
  Variable first second : Id -> effect W Id Id.
  Variable s : handler_stack Id.
  Variable heap : W -> object_heap Id.
  Variable caller : list Id.
  Variable x y : Id.
  Variable w : W.
  Local Notation outer := (caller ++ handled_ids s).
  Local Notation trace := (suppression_trace
    (with_context model first x) (with_context model second y)).

  Definition blocks_exit (r : bool * result) (σ : W * option Id) :=
    σ.2 = pending r.2 ∧ trace w r σ.1 ∧ heap_closed (heap σ.1) ∧
    Forall (live (heap σ.1)) (manager_output r.2 ++ (if r.1 then [] else [y]) ++ outer).

  Variable left right : Id -> sequential_job (W * option Id) result.
  Local Notation job := (after_suppression (left x) (right y)).
  Local Notation machine := (sequential_language (job_machine job)).
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id),
    !ghost_mapG Σ nat (handler_stack Id)}.
  Variable extra : object_names -> W -> iProp Σ.
  Local Notation rt γ η δ := (managed_runtime γ η δ heap (extra γ) s).

  (* A single graph and set of handler tickets back both calls. Even
     when the two inputs alias, each position has an independent root.
     A skipped manager is still available to the caller. *)
  Theorem graph_two_blocks reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ x :: y :: outer) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w) ->
    (∀ `{!invGS Σ} γ η δ,
      ⊢ context_spec model (rt γ η δ) (root γ) first (root γ) (job_binding δ left)
      ∗ context_spec model (rt γ η δ) (root γ) second (root γ) (job_binding δ right)) ->
    adequate (Λ:=machine) NotStuck (job_start job) (w,None) blocks_exit.
  Proof.
    intros Hclosed Hlive Hinit Hlink. apply (token_adequacy machine Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update _ δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ x :: y :: outer)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros a Ha. rewrite elem_of_list_to_set_disj in Ha.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app !list_roots_cons list_roots_app) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hfirst & Hsecond & Hcaller & Houter)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "Hextra".
    iMod (scope_control s) as (η) "Hc".
    iPoseProof (Hlink _ γ η δ) as "[Hleft Hright]".
    iPoseProof (wp_two_blocks δ model (rt γ η δ) (root γ) (root γ)
      first second left right x y w
      with "Hleft Hright Hfirst Hsecond [Ht Hs Hextra Hc Houter]") as "Hrun".
    { iSplitR "Hc Houter"; first by iFrame.
      iFrame "Hc". by iApply scope_refs. }
    iModIntro. iApply (sequential_wand with "Hrun").
    iIntros ([more r]) "H".
    iDestruct "H" as (u Hrun) "(Hout & [(Ht & Hg & _) [_ Houter]] & Hreserved)".
    iDestruct "Hg" as (rs) "[Hs Herr]".
    iDestruct (store_closed with "Hs") as %Hu.
    iDestruct (list_roots_live _ _ _ (manager_output r ++ (if more then [] else [y]) ++ outer)
      with "Hs [Hout Herr Hcaller Hreserved Houter]") as %Hrefs.
    { iEval (rewrite scope_refs) in "Houter". rewrite !list_roots_app.
      iFrame "Hcaller Houter". iSplitR "Hreserved".
      - destruct r as [[a|]|e];
          rewrite /manager_output /list_roots /= ?big_sepL_singleton ?big_sepL_nil; iFrame; done.
      - destruct more; rewrite /list_roots /= ?big_sepL_singleton ?big_sepL_nil; iFrame; done. }
    iExists (u,pending r). iFrame "Ht". done.
  Qed.
End Graph.
