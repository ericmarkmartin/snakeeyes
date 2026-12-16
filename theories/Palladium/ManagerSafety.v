From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects ExceptionStack Interop
  CallStack ContextManager.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Collection Tracing
  GraphBootstrap Size ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding Lockstep SequentialWP TokenAdequacy
  StackWP ExpressionGraph HandlerAssets Phases PhaseWP ManagerControl ManagerStack ManagerAssets.

Definition manager_output {Id} (out : api_result (completion Id) Id) :=
  match out with
  | Returned (Completed x) => [x]
  | Returned Suppressed => []
  | Raised e => [e]
  end.

Section Safety.
  Context {W Slot Frame Native C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Variable heap : W -> object_heap Id.
  Variable caller : list Id.
  Variable x : Id.
  Variable w : W.
  Local Notation model := (stack_context p s config).
  Local Notation body := (stack_block p s block).
  Local Notation run := (manager_program (manager_calls p s config block)).
  Local Notation outer := (caller ++ handled_ids s).
  Local Notation job := (run x).
  Local Notation seq := (job_machine job).

  Definition manager_result out (σ : W * option Id) :=
    σ.2 = pending out ∧ with_context model body x w out σ.1 ∧
    heap_closed (heap σ.1) ∧ Forall (live (heap σ.1)) (manager_output out ++ outer).

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id),
    !ghost_mapG Σ nat (handler_stack Id)}.
  Variable extra : object_names -> W -> iProp Σ.

  (* The temporary x is consumed. The caller can include x again
     in its own list if it keeps an independent reference. Suppression
     retains the caller and enclosing handler slots only. *)
  Theorem graph_manager_safe reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ x :: outer) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w) ->
    (∀ `{!invGS Σ} γ η δ,
      ⊢ context_spec model (managed_runtime γ η δ heap (extra γ) s)
        (root γ) body (root γ) (job_binding δ run)) ->
    adequate (Λ:=sequential_language seq) NotStuck (job_start job) (w,None) manager_result.
  Proof.
    intros Hclosed Hlive Hinit Hlinked.
    apply (token_adequacy (sequential_language seq) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update seq δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ x :: outer)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app list_roots_cons list_roots_app) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hx & Hcaller & Houter)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "Hextra".
    iMod (scope_control s) as (η) "Hc".
    iPoseProof (Hlinked _ γ η δ) as "#Hlink".
    iPoseProof ("Hlink" $! x w with "Hx [Ht Hs Hextra Hc Houter]") as "Hrun".
    { iSplitR "Hc Houter".
      - by iFrame.
      - iFrame "Hc". by iApply scope_refs. }
    iModIntro. iApply (sequential_wand seq δ (job_start job) with "Hrun").
    iIntros (out) "H".
    iDestruct "H" as (u Hrun) "(Hout & (Ht & Hg & _) & _ & Houter)".
    iDestruct "Hg" as (rs) "[Hs Herr]".
    iDestruct (store_closed with "Hs") as %Hu.
    iDestruct (list_roots_live _ _ _ (manager_output out ++ outer)
      with "Hs [Hout Herr Hcaller Houter]") as %Hrefs.
    { iEval (rewrite scope_refs) in "Houter". rewrite !list_roots_app.
      iFrame "Hcaller Houter". destruct out as [[a|]|e];
        rewrite /manager_output /list_roots /= ?big_sepL_singleton ?big_sepL_nil;
        iFrame; done. }
    iExists (u,pending out). iFrame "Ht". done.
  Qed.
End Safety.
