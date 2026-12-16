From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager
  ExceptionStack Tracing.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Collection Tracing
  GraphBootstrap ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Lockstep SequentialWP TokenAdequacy
  ExpressionGraph HandlerAssets Phases PhaseWP ManagerAssets ManagerSafety
  AfterSuppression SuppressionWP ScopedCompletion.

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
    intros Hclosed Hlive Hinit Hlink.
    apply (scoped_completion_safe s heap caller (@snd bool _) (λ r, if r.1 then [] else [y])
      (trace w) job w [x;y] Σ extra reserve Hclosed Hlive Hinit).
    intros Hinv γ η δ. iIntros "Hin Hw".
    iEval (rewrite list_roots_cons /list_roots big_sepL_singleton) in "Hin".
    iDestruct "Hin" as "[Hx Hy]".
    iPoseProof (Hlink _ γ η δ) as "[Hleft Hright]".
    iPoseProof (wp_two_blocks δ model (rt γ η δ) (root γ) (root γ)
      first second left right x y w with "Hleft Hright Hx Hy Hw") as "Hrun".
    iApply (sequential_wand with "Hrun"). iIntros ([more out]) "H".
    iDestruct "H" as (u Hrun) "(Hout & Hw & Hreserved)".
    iExists u. iSplit; first done. iFrame "Hout Hw".
    destruct more; rewrite /list_roots /= ?big_sepL_singleton ?big_sepL_nil; iFrame; done.
  Qed.
End Graph.
