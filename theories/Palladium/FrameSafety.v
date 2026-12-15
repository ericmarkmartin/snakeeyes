From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size.
From SnakeEyes.Palladium Require Import Language Execution ReturnObject FrameLink FrameEmbedding FrameTransfer
  Binding Resources Typing ReturnResources ReturnTyping FrameTyping Safety.

Section Adequacy.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ bool,
    !ghost_varG Σ (machine_state (result_world W Id) Id),
    !ghost_varG Σ (machine_state W Id)}.
  Local Notation lang := (linked_machine m).
  Local Notation state := (linked_state W Id).

  Lemma linked_agree π δ ε (σ τ : state) :
    linked_token π δ ε σ -∗ linked_token π δ ε τ -∗ ⌜σ = τ⌝.
  Proof.
    destruct σ as [s|s], τ as [t|t]; iIntros "[Hi Hs] [Hj Ht]";
      iDestruct (ghost_var_agree with "Hi Hj") as %Hphase; try discriminate.
    - iDestruct (ghost_var_agree with "Hs Ht") as %->. done.
    - iDestruct (ghost_var_agree with "Hs Ht") as %->. done.
  Qed.

  Theorem linked_adequacy w p (φ : outcome Id -> state -> Prop) :
    (∀ `{!invGS Σ} π δ ε, phase π false -∗
      machine_token δ ((w,None),None) -∗ ghost_var ε 1 (w,(None : option Id)) -∗
      linked_wp m π δ ε p (λ out, ∃ τ, linked_token π δ ε τ ∗ ⌜φ out τ⌝)%I) ->
    adequate (Λ := lang) NotStuck p (inl ((w,None),None)) φ.
  Proof.
    intros Hprogram. apply adequate_alt.
    intros threads final [n [κs Hsteps]]%erased_steps_nsteps.
    eapply (wp_strong_adequacy Σ lang _ _ _ _ _ _ _ _ (λ _, 0)); last done.
    iIntros (Hinv). iMod (ghost_var_alloc false) as (π) "[Hphase Hg]".
    iMod (ghost_var_alloc ((w,(None : option Id)),(None : option Id))) as (δ) "[HI Ht]".
    iMod (ghost_var_alloc (w,(None : option Id))) as (ε) "Hnew".
    iPoseProof (Hprogram Hinv π δ ε with "Hg Ht Hnew") as "Hwp".
    iExists (λ σ _ _ _, linked_token π δ ε σ),
      [(λ out, ∃ τ, linked_token π δ ε τ ∗ ⌜φ out τ⌝)%I], (λ _, True%I),
      (λ _ _ _ _, fupd_intro _ _).
    iModIntro. simpl. iFrame "Hphase HI Hwp".
    iIntros (initial forks -> _ Hsafe) "HI Hpost _".
    iApply fupd_mask_intro_discard; first done. iSplit; last done.
    iDestruct (big_sepL2_cons_inv_r with "Hpost") as (e tail ->) "[He Htail]".
    iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
    iIntros (out rest [= -> <-]).
    iDestruct "He" as (τ) "[Ht %Hφ]".
    iDestruct (linked_agree with "HI Ht") as %->. done.
  Qed.
End Adequacy.

Section Typing.
  Context {W Slot F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ bool,
    !ghost_varG Σ (machine_state (result_world W Id) Id),
    !ghost_varG Σ (machine_state W Id)}.
  Local Notation lang := (linked_machine m).

  Definition caller_exit (φ : outcome Id -> machine_state W Id -> Prop) out
      (σ : linked_state W Id) :=
    ∃ τ, σ = inr τ ∧ exit_valid heap out τ ∧ φ out τ.

  Theorem linked_state_adequacy xs body next w φ :
    (∀ δ ε, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜linked_typed m γ δ ε heap extra Γ body next Q⌝ ∗
      list_roots γ xs ∗ graph_runtime heap γ id extra w None ∗ evidence Γ w ∗
      (∀ after out, graph_runtime heap γ id extra after (pending_error out) -∗
        Q after out -∗ ⌜φ out (after,pending_error out)⌝)) ->
    adequate (Λ := lang) NotStuck (Callee (Running xs body) next)
      (inl ((w,None),None)) (caller_exit φ).
  Proof.
    intros Hinit. apply (linked_adequacy m Σ). iIntros (Hinv π δ ε) "Hg Ht Hnew".
    iApply (linked_update m π δ ε).
    iMod (Hinit δ ε) as (γ extra Γ Q Hnames Htyped) "(Hlocals & Hw & Htypes & Hpost)".
    subst xs. iPoseProof (linked_typed_sound m γ δ ε heap extra π Γ body next Q w Htyped
      with "Hg Hnew Hlocals Htypes Ht Hw") as "Hwp".
    iModIntro. iApply (linked_wand with "Hwp"). iIntros (out) "[Hg H]".
    iDestruct "H" as (after) "([Ht Hr] & HQ)".
    iDestruct (graph_exit heap Σ γ extra after out with "Hr") as %Hvalid.
    iDestruct ("Hpost" with "Hr HQ") as %Hφ.
    iExists (inr (after,pending_error out)). iFrame "Hg Ht".
    iPureIntro. by eexists.
  Qed.
End Typing.
