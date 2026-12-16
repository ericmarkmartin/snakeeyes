From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects ExceptionStack Interop CallStack.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap Size
  Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding Lockstep SequentialWP TokenAdequacy
  StackWP ExpressionGraph ExpressionTransition HandlerControl HandlerRuns HandlerAssets HandlerWP.

Definition handler_inputs {Id} (s : handler_stack Id) f xs handle :=
  f :: handle :: xs ++ handled_ids s.

Section Safety.
  Context {W Frame Native C K : Type} `{Countable Id}.
  Local Notation scope := (handler_stack Id).
  Variable p : scope -> procedures W Id Id Frame Native C K.
  Variable m : scope -> call_semantics W Id Id Frame Native.
  Variable heap : W -> object_heap Id.
  Variable s : scope.
  Variable f : Id.
  Variable xs : list Id.
  Variable handle : Id.
  Variable w : W.
  Local Notation inner := (scope_program p).
  Local Notation seq := (handler_sequence inner s (callback_start handle)).
  Local Notation start := (run_scope inner s None (Dispatching f xs [])).
  Local Notation inputs := (handler_inputs s f xs handle).

  Definition scope_exit (r : scope * api_result Id Id) (σ : W * option Id) :=
    r.1 = s ∧ σ.2 = pending r.2 ∧ handled_call m s f xs handle w r.2 σ.1 ∧
    heap_closed (heap σ.1) ∧ Forall (live (heap σ.1)) (exit_identity r.2 :: inputs).

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id),
    !ghost_mapG Σ nat (handler_stack Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation shared γ δ := (physical δ (graph_runtime heap γ id (extra γ))).

  (* Bootstrap all occupied enclosing slots, including duplicate
     identities. The caller and its saved handlers are still live
     after either exit, with the original visibility restored. *)
  Theorem graph_handler_safe reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ inputs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ u e, extra γ u (Some e) ==∗ extra γ u None) ->
    (∀ `{!invGS Σ} γ δ t, ⊢ call_spec (m t) (shared γ δ) (root γ) (stack_call (p t) δ)) ->
    adequate (Λ:=sequential_language seq) NotStuck start (w,None) scope_exit.
  Proof.
    intros Hclosed Hlive Hinit Hmove Hlinked.
    apply (token_adequacy (sequential_language seq) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update seq δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ inputs)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset /handler_inputs
      list_roots_app !list_roots_cons list_roots_app) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hf & Hh & Hxs & Houter)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "Hextra".
    iMod (scope_control s) as (η) "Hc".
    iModIntro. iApply (wp_handle_call p m γ heap (extra γ) δ η s handle f xs w _
      (Hmove γ) with "[] Hf Hxs Hh [Hc Houter] [$Ht $Hextra Hs]").
    - iIntros "!>" (t). by iApply Hlinked.
    - rewrite /scope_assets scope_refs. by iFrame.
    - by iExists _; iFrame.
    - iIntros (out u Hrun) "Hf Hxs Hh Hr [_ Houter] [Ht [Hgraph _]]".
      iDestruct "Hgraph" as (rs) "[Hs Herr]".
      iDestruct (store_closed with "Hs") as %Hu.
      iAssert (root γ (exit_identity out)) with "[Hr Herr]" as "Hout"; first by destruct out.
      iDestruct (list_roots_live _ _ _ (exit_identity out :: inputs)
        with "Hs [Hout Hf Hh Hxs Houter]") as %Hroots.
      { iEval (rewrite scope_refs) in "Houter".
        rewrite /handler_inputs !list_roots_cons list_roots_app. by iFrame. }
      iExists (u,pending out). by iFrame.
  Qed.
End Safety.
