From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects.
From SnakeEyes.Iris Require Import Effects Methods Ownership RootList Collection Tracing
  GraphBootstrap Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Lockstep SequentialWP TokenAdequacy
  ExpressionGraph ExpressionTransition.

Section Adequacy.
  Context {T W : Type} `{Countable Id}.
  Variable m : sequential T (api_result Id Id) (W * option Id).
  Variable start : T.
  Variable action : effect W Id Id.
  Variable heap : W -> object_heap Id.
  Variable f : Id.
  Variable xs : list Id.
  Variable w : W.

  Definition dispatch_exit_facts r after :=
    action w r after ∧ heap_closed (heap after) ∧
    Forall (live (heap after)) (exit_identity r :: f :: xs).

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation shared γ δ := (physical δ (graph_runtime heap γ id (extra γ))).

  (* A complete sequential client can obtain its callable and argument
     loans from the graph and return one owned identity. The client may
     include several invocations, branching or exception handlers. *)
  Theorem graph_dispatch_safe reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, root γ f -∗ positional_refs (root γ) xs -∗ shared γ δ w None -∗
      sequential_wp m δ start (λ out, ∃ t, ⌜action w out t⌝ ∗
        (root γ f ∗ positional_refs (root γ) xs ∗ success_refs (root γ) out) ∗
        shared γ δ t (pending out))%I) ->
    adequate (Λ:=sequential_language m) NotStuck start (w,None)
      (λ out σ, σ.2 = pending out ∧ dispatch_exit_facts out σ.1).
  Proof.
    intros Hclosed Hlive Hinit Hwp.
    apply (token_adequacy (sequential_language m) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update m δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ f :: xs)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app list_roots_cons) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hf & Hxs)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "He".
    iModIntro. iApply (sequential_wand m δ with "[-]").
    - iApply (Hwp with "Hf Hxs [$Ht $He Hs]"). by iExists _; iFrame.
    - iIntros (out) "H". iDestruct "H" as (t Hrun) "((Hf & Hxs & Hr) & Ht & Hstate & _)".
      iDestruct "Hstate" as (rs) "[Hs Herr]".
      iDestruct (store_closed with "Hs") as %Hheap.
      iAssert (root γ (exit_identity out)) with "[Hr Herr]" as "Hout"; first by destruct out.
      iDestruct (list_roots_live _ _ _ (exit_identity out :: f :: xs)
        with "Hs [Hout Hf Hxs]") as %Hroots; first by rewrite !list_roots_cons; iFrame.
      iExists (t,pending out). by iFrame.
  Qed.
End Adequacy.
