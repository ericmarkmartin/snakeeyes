From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop CallStack RetryOnce.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP GraphDispatch
  SequentialRetry RetryBinding RetryDispatch.

Definition discard_indicator {W E} (_ : E) (w u : W) := u = w.

Section Clear.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation runtime := (graph_runtime heap γ id extra).

  (* Consume exactly the pending root. The remaining multiset includes
     all caller aliases and must survive every cleanup outcome. *)
  Lemma release_pending (release : Id -> W -> W -> Prop) :
    (∀ e w, ∃ u, release e w u) ->
    (∀ e w u rs, release e w u -> object_store γ (heap w) rs -∗ extra w (Some e) ==∗
      object_store γ (heap u) rs ∗ extra u None) ->
    ⊢ supports_release release runtime.
  Proof.
    intros Hen Hupdate. iIntros "!>" (e w) "[Hs Hex]". iSplit; first by iPureIntro; apply Hen.
    iIntros (u Hrelease). iDestruct "Hs" as (rs) "[Hs Herr]".
    iMod (root_release with "Hs Herr") as "Hs".
    iMod (Hupdate _ _ _ _ Hrelease with "Hs Hex") as "[Hs Hex]".
    iModIntro. iFrame "Hex". by iExists _; iFrame.
  Qed.

  Lemma discard_pending :
    (∀ w e, extra w (Some e) ==∗ extra w None) ->
    ⊢ supports_release discard_indicator runtime.
  Proof.
    intros Hex. apply release_pending.
    - intros e w. by exists w.
    - intros e w u rs ->. iIntros "$ H". by iApply Hex.
  Qed.
End Clear.

Section Program.
  Context {W Frame Native C K : Type} `{Countable Id}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable release : Id -> W -> W -> Prop.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation core γ := (graph_runtime heap γ id (extra γ)).
  Local Notation inner := (stack_sequence p).
  Local Notation start f xs := (Dispatching f xs []).

  Theorem retry_graph_safe f xs w reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ, ⊢ supports_release release (core γ)) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (physical δ (core γ)) (root γ) (stack_call p δ)) ->
    adequate (Λ:=retry_language inner (start f xs) release) NotStuck
      (start_retry inner (start f xs)) (w,None)
      (λ out σ, σ.2 = pending out ∧
        dispatch_exit_facts (retry_once (call m f xs) release) heap f xs w out σ.1).
  Proof.
    intros Hclosed Hlive Hinit Hrelease Hlinked.
    apply (graph_dispatch_safe _ _ _ heap f xs w Σ extra reserve Hclosed Hlive Hinit).
    iIntros (Hinv γ δ) "Hf Hxs Hw".
    iPoseProof (retry_dispatch p m δ (core γ) (root γ) release with "[] []") as "#H".
    - by iApply Hlinked.
    - by iApply Hrelease.
    - by iApply ("H" $! f xs w with "Hf Hxs Hw").
  Qed.
End Program.
