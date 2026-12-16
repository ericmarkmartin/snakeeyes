From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership RootList Collection
  Tracing GraphBootstrap Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionGraph ExpressionTransition
  StackWP StackLink StackNative.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).

  Lemma graph_copy_reference : ⊢ copy_reference core hold.
  Proof.
    iIntros "!>" (x w) "Hx [Hs He]". iDestruct "Hs" as (rs) "[Hs _]".
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hy)".
    iModIntro. iFrame "Hx Hy He". iExists _. by iFrame.
  Qed.

  Context {Frame Native : Type} `{!ghost_varG Σ (machine_state W Id)}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable fallback : positional W Id Id.
  Variable δ : gname.

  (* An unsupported call raises an existing exception, leaving the
     world unchanged. All caller loans survive the exceptional exit. *)
  Lemma graph_fallback err :
    (∀ f xs w r after, resolve m f xs w = OtherEntry ->
      fallback f xs w r after <-> r = Raised err ∧ after = w) ->
    (∀ f xs w, resolve m f xs w = OtherEntry -> enter m OtherEntry f xs w (Raised err) w) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    ⊢ body_spec m (physical δ core) hold OtherEntry (external_entry fallback δ).
  Proof.
    iIntros (Hstep Hspec Hlive Hraise). iIntros "!>" (f xs w Hsel) "Hf Hxs [Ht [Hstate He]]".
    iExists w. iFrame "Ht". iSplit.
    { iPureIntro. exists (Raised err), w. by apply Hstep. }
    iIntros (r after Hr) "Ht". apply (Hstep _ _ _ _ _ Hsel) in Hr as [-> ->].
    iDestruct "Hstate" as (rs) "[Hs _]".
    iMod (root_acquire _ _ _ err (Hlive w) with "Hs") as "[Hs Herr]".
    iMod (Hraise with "He") as "He".
    iModIntro. iExists w. iSplit; first by iPureIntro; apply Hspec.
    iFrame "Hf Hxs Ht He". iExists _. by iFrame.
  Qed.
End Graph.

Section Adequacy.
  Context {W Frame Native C K : Type} `{Countable Id}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable heap : W -> object_heap Id.

  Definition stack_graph_exit f xs w out after :=
    call m f xs w out after ∧ heap_closed (heap after) ∧
    Forall (live (heap after)) (exit_identity out :: f :: xs).

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation runtime γ := (graph_runtime heap γ id (extra γ)).

  Theorem graph_stack_safe f xs w reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (physical δ (runtime γ)) (root γ) (stack_call p δ)) ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit f xs w out σ.1).
  Proof.
    intros Hclosed Hlive Hinit Hlink.
    apply (linked_stack_safe p m _ _ _ _ Σ).
    iIntros (Hinv δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ f :: xs)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app list_roots_cons) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hf & Hxs)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "He".
    iModIntro. iExists (runtime γ), (root γ). iSplit; first by iApply Hlink.
    iFrame "Hf Hxs He". iSplitL "Hs"; first by iExists _; iFrame.
    iIntros (out after Hrun) "Hf Hxs Hout [Hstate _]".
    iDestruct "Hstate" as (rs) "[Hs Herr]".
    iDestruct (store_closed with "Hs") as %Hheap.
    iAssert (root γ (exit_identity out)) with "[Hout Herr]" as "Hr"; first by destruct out.
    iDestruct (list_roots_live _ _ _ (exit_identity out :: f :: xs)
      with "Hs [Hr Hf Hxs]") as %Hroots; first by rewrite !list_roots_cons; iFrame.
    by iPureIntro.
  Qed.
End Adequacy.
