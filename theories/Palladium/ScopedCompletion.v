From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager ExceptionStack Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap
  ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Lockstep SequentialWP TokenAdequacy
  ExpressionGraph HandlerAssets Phases PhaseWP ManagerAssets.

Definition completion_output {Id} (out : api_result (completion Id) Id) :=
  match out with
  | Returned (Completed x) => [x]
  | Returned Suppressed => []
  | Raised e => [e]
  end.

Section Graph.
  Context {W R : Type} `{Countable Id}.
  Variable s : handler_stack Id.
  Variable heap : W -> object_heap Id.
  Variable caller : list Id.
  Variable observe : R -> api_result (completion Id) Id.
  Variable retained : R -> list Id.
  Variable action : R -> W -> Prop.
  Local Notation outer := (caller ++ handled_ids s).

  Definition scoped_exit r (σ : W * option Id) :=
    σ.2 = pending (observe r) ∧ action r σ.1 ∧ heap_closed (heap σ.1) ∧
    Forall (live (heap σ.1)) (completion_output (observe r) ++ retained r ++ outer).

  Variable job : sequential_job (W * option Id) R.
  Variable w : W.
  Variable inputs : list Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id),
    !ghost_mapG Σ nat (handler_stack Id)}.
  Variable extra : object_names -> W -> iProp Σ.
  Local Notation rt γ η δ := (managed_runtime γ η δ heap (extra γ) s).
  Local Notation machine := (sequential_language (job_machine job)).

  (* Caller and enclosing handler slots are framed. The program
     separately receives its inputs and returns each surviving slot,
     including unused inputs on short-circuit branches. *)
  Theorem scoped_completion_safe reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ inputs ++ outer) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w) ->
    (∀ `{!invGS Σ} γ η δ, list_roots γ inputs -∗ rt γ η δ w None -∗
      job_wp δ job (λ r, ∃ u, ⌜action r u⌝ ∗ list_roots γ (retained r) ∗
        completion_resources (root γ) (observe r) ∗ rt γ η δ u (pending (observe r)))) ->
    adequate (Λ:=machine) NotStuck (job_start job) (w,None) scoped_exit.
  Proof.
    intros Hclosed Hlive Hinit Hrun. apply (token_adequacy machine Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update _ δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ inputs ++ outer)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros x Hx. rewrite elem_of_list_to_set_disj in Hx.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset !list_roots_app) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hin & Hcaller & Houter)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "Hextra".
    iMod (scope_control s) as (η) "Hc".
    iPoseProof (Hrun _ γ η δ with "Hin [Ht Hs Hextra Hc Houter]") as "Hwp".
    { iSplitR "Hc Houter"; first by iFrame.
      iFrame "Hc". by iApply scope_refs. }
    iModIntro. iApply (sequential_wand with "Hwp").
    iIntros (r) "H". iDestruct "H" as (u Hact)
      "(Hretained & Hout & (Ht & Hg & _) & _ & Houter)".
    iDestruct "Hg" as (rs) "[Hs Herr]".
    iDestruct (store_closed with "Hs") as %Hu.
    iDestruct (list_roots_live _ _ _ (completion_output (observe r) ++ retained r ++ outer)
      with "Hs [Hretained Hout Herr Hcaller Houter]") as %Hrefs.
    { iEval (rewrite scope_refs) in "Houter". rewrite !list_roots_app.
      iFrame "Hretained Hcaller Houter". destruct (observe r) as [[a|]|e];
        rewrite /completion_output /list_roots /= ?big_sepL_singleton ?big_sepL_nil;
        iFrame; done. }
    iExists (u,pending (observe r)). iFrame "Ht". done.
  Qed.
End Graph.
