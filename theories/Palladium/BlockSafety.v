From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionOwnership
  ExpressionBoundary ExpressionGraph ExpressionFrame OperandSort SortServices SortProgress
  Block BlockCompiler BlockCheck BlockTyping BlockObservation BlockAtomic.

Section Safety.
  Context {W : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable heap : W -> object_heap Id.
  Variable post : expression_result Id -> W -> Prop.

  Definition block_exit inputs out after :=
    post out after ∧ heap_closed (heap after) ∧
      Forall (live (heap after)) (result_roots out ++ input_roots table inputs).

  Context (Σ : gFunctors) `{!objectsG Σ Id}.

  Theorem typed_block_safe program inputs w :
    (⊢ |==> ∃ γ policy,
      protected_frame γ heap policy (input_roots table inputs) w None ∗
      ⌜segments_typed api table γ heap policy AtomicCalls post program inputs w⌝) ->
    run_segments api table Required program inputs w (block_exit inputs).
  Proof.
    intros Hinit. apply (@pure_soundness (iPropI Σ) _ _). iApply bupd_elim.
    iMod Hinit as (γ policy) "[H %Htyped]". iModIntro.
    iApply (segments_continue api table γ heap policy program inputs w post _ Htyped with "H").
    iIntros (r t Hpost) "Hr". iDestruct (protected_live with "Hr") as %Hlive.
    by iPureIntro.
  Qed.
End Safety.

Section Source.
  Context `{EqDecision Name} {W : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable b : local_block Name Id.
  Variable xs : list Id.
  Variable heap : W -> object_heap Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation table := (body_pool (returning b)).
  Local Notation inputs := (body_inputs xs).
  Local Notation held := (input_roots table inputs).
  Local Notation result := (block_exit table heap post inputs).
  Context (Σ : gFunctors) `{!objectsG Σ Id}.

  (* The functional postcondition need only handle the source
     outcomes that can actually occur. Safety of every intermediate
     operation and liveness of the caller's roots come from typing. *)
  Theorem analyzed_block_safe program w s :
    analyze_block b (length xs) = Some (s,program) ->
    (⊢ |==> ∃ γ policy, protected_frame γ heap policy held w None ∗
      ⌜block_services api table γ heap policy AtomicCalls program inputs w⌝) ->
    (∀ r t, result_has_sort s r ->
      evaluate_block api Possible b xs w (λ v u, v = r ∧ u = t) -> post r t) ->
    evaluate_block api Required b xs w result ∧
    ∃ r t, block_effect api table program inputs w r t ∧ result r t.
  Proof.
    intros Hsort Hinit Hpost. apply analyze_block_iff in Hsort as [Hlower Hcheck].
    rewrite (compile_block _ _ _ _ _ _ _ Hlower).
    suff Hsafe : run_segments api table Required program inputs w result.
    { split; first done. by apply block_witness. }
    apply (typed_block_safe api table heap post Σ).
    iMod Hinit as (γ policy) "[H %Hservices]". iModIntro. iExists γ, policy. iFrame.
    iPureIntro. eapply check_segments_typed; [exact Hcheck|exact Hservices|].
    intros r t Hr Hrun. apply Hpost; first done. by apply (compile_block _ _ _ _ _ _ _ Hlower).
  Qed.

  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Variable reserve : list Id.

  Corollary analyzed_block_graph program w s :
    analyze_block b (length xs) = Some (s,program) ->
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ held) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ, block_services api table γ heap (private_roots (extra γ))
      AtomicCalls program inputs w) ->
    (∀ r t, result_has_sort s r ->
      evaluate_block api Possible b xs w (λ v u, v = r ∧ u = t) -> post r t) ->
    evaluate_block api Required b xs w result ∧
    ∃ r t, block_effect api table program inputs w r t ∧ result r t.
  Proof.
    intros Hcheck Hclosed Hlive Hinit Hservices Hpost.
    eapply analyzed_block_safe; [exact Hcheck| |exact Hpost].
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ held)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app) in "Hroots".
    iDestruct "Hroots" as "[Hreserve Hheld]".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "He".
    iModIntro. iExists γ, (private_roots (extra γ)). iSplitL.
    - by iApply (recover_ledger with "Hs He Hheld").
    - iPureIntro. apply Hservices.
  Qed.
End Source.
