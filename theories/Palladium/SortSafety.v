From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionMachine
  ExpressionRuns ExpressionOwnership ExpressionBoundary ExpressionSafety ExpressionGraph
  ExpressionRefinement OperandSort SortProgress SortCheck SortServices SortTyping.

Section Safety.
  Context `{EqDecision Name} {W : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Local Notation inputs := (locals.*2).
  Local Notation lang := (expression_machine api table inputs).
  Local Notation held := (input_roots table inputs).

  (* A caller may choose a postcondition on the identity, scalar or
     exception and the precise final world. The sort proof comes from
     the checker. The only remaining pure premise concerns the source
     relation on complete evaluations, never intermediate bytecode. *)
  Theorem analyzed_safe statement s code w (post : expression_result Id -> W -> Prop) :
    analyze_return table locals statement = Some (s,code) ->
    (⊢ |==> ∃ γ roots,
      protected_frame γ heap roots held w None ∗
      ⌜services api table inputs γ heap roots AtomicCalls [] code w⌝) ->
    (∀ out after, result_has_sort s out ->
      evaluate_return api table locals Possible statement w
        (λ r u, r = out ∧ (u,pending r) = (after,pending out)) -> post out after) ->
    adequate (Λ:=lang) NotStuck (Evaluating [] code) (w,None)
      (expression_exit table heap post inputs).
  Proof.
    intros Hcheck Hinit Hpost.
    have Hlower := proj1 (proj1 (analyze_return_iff _ _ _ _ _) Hcheck).
    apply (expression_safe _ _ _ _ Σ).
    iMod Hinit as (γ roots) "[Hframe %Hservices]". iModIntro.
    iExists γ, roots. iFrame. iPureIntro.
    eapply type_reachable.
    - exact (analyzed_typed _ _ _ _ _ _ _ _ _ _ Hcheck Hservices).
    - intros r after k Hsort Hrun. apply Hpost; first done.
      apply (lower_return_possible _ _ _ _ _ Hlower). by exists k.
  Qed.

  (* The graph implementation can keep arbitrary additional roots
     private. The held list includes each occurrence of aliased local,
     constant and name references. *)
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Variable reserve : list Id.

  Corollary analyzed_graph_safe statement s code w (post : expression_result Id -> W -> Prop) :
    analyze_return table locals statement = Some (s,code) ->
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ held) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ, services api table inputs γ heap (private_roots (extra γ))
      AtomicCalls [] code w) ->
    (∀ out after, result_has_sort s out ->
      evaluate_return api table locals Possible statement w
        (λ r u, r = out ∧ (u,pending r) = (after,pending out)) -> post out after) ->
    adequate (Λ:=lang) NotStuck (Evaluating [] code) (w,None)
      (expression_exit table heap post inputs).
  Proof.
    intros Hcheck Hclosed Hlive Hinit Hservices Hpost.
    eapply analyzed_safe; [exact Hcheck| |exact Hpost].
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
End Safety.
