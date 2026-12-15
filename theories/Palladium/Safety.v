From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList Size Contract Reference.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing.

Section StatePostcondition.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ (machine_state W Id)}.

  (* At the exit of the only initial frame, agreement with Iris's
     state interpretation identifies the actual post-state. *)
  Theorem program_state_adequacy (p : process Id F) σ
      (φ : outcome Id -> machine_state W Id -> Prop) :
    (∀ `{!invGS Σ} δ, machine_token δ σ -∗
      program_wp m δ p (λ v, ∃ τ, machine_token δ τ ∗ ⌜φ v τ⌝)%I) ->
    adequate (Λ := palladium m) NotStuck p σ φ.
  Proof.
    intros Hprogram. apply adequate_alt.
    intros threads final [n [κs Hsteps]]%erased_steps_nsteps.
    eapply (wp_strong_adequacy Σ (palladium m) _ _ _ _ _ _ _ _ (λ _, 0)); last done.
    iIntros (Hinv). iMod (ghost_var_alloc σ) as (δ) "[HI Hstate]".
    iPoseProof (Hprogram Hinv δ with "Hstate") as "Hwp".
    iExists (λ σ _ _ _, machine_token δ σ),
      [(λ v, ∃ τ, machine_token δ τ ∗ ⌜φ v τ⌝)%I], (λ _, True%I),
      (λ _ _ _ _, fupd_intro _ _).
    iModIntro. simpl. iFrame "HI Hwp".
    iIntros (initial forks -> _ Hsafe) "HI Hpost _".
    iApply fupd_mask_intro_discard; first done. iSplit; last done.
    iDestruct (big_sepL2_cons_inv_r with "Hpost") as (e tail ->) "[He Htail]".
    iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
    iIntros (out rest [= -> <-]).
    iDestruct "He" as (τ) "[Ht %Hφ]".
    iDestruct (ghost_var_agree with "HI Ht") as %->. done.
  Qed.
End StatePostcondition.

(* Initialization chooses the ghost names and refinements. Neither
   appears in the operational safety statement. *)
Section Safety.
  Context {W Slot F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.

  Definition exit_valid (out : outcome Id) (σ : machine_state W Id) :=
    σ.2 = pending_error out ∧ heap_closed (heap σ.1) ∧
    ∀ e, σ.2 = Some e -> live (heap σ.1) e.

  Lemma graph_exit γ extra after out :
    graph_runtime heap γ id extra after (pending_error out) -∗
    ⌜exit_valid out (after,pending_error out)⌝.
  Proof.
    iIntros "[Hg _]". iDestruct "Hg" as (roots) "[Hs He]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    rewrite /exit_valid /=. iSplit; first done. iSplit; first done.
    iIntros (e Hpending). iEval (rewrite Hpending /=) in "He". by iApply (root_live with "Hs He").
  Qed.

  Theorem typed_state_adequacy xs body w (φ : outcome Id -> machine_state W Id -> Prop) :
    (∀ δ, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜typed m γ δ heap extra Γ body Q⌝ ∗
      list_roots γ xs ∗ graph_runtime heap γ id extra w None ∗ evidence Γ w ∗
      (∀ after out, graph_runtime heap γ id extra after (pending_error out) -∗
        Q after out -∗ ⌜φ out (after,pending_error out)⌝)) ->
    adequate (Λ := palladium m) NotStuck (Running xs body) (w,None) φ.
  Proof.
    intros Hinit. apply (program_state_adequacy m Σ). iIntros (Hinv δ) "Ht".
    iApply (program_update m δ).
    iMod (Hinit δ) as (γ extra Γ Q Hnames Htyped) "(Hlocals & Hw & Htypes & Hpost)".
    rewrite -Hnames.
    iPoseProof (typed_sound m γ δ heap extra Γ body Q Htyped w
      with "[$Hlocals $Hw $Htypes $Ht]") as "Hwp".
    iModIntro. iApply (program_wand with "Hwp"). iIntros (out) "H".
    iDestruct "H" as (after) "([Ht Hr] & HQ)".
    iExists (after,pending_error out). iFrame "Ht". by iApply ("Hpost" with "Hr HQ").
  Qed.

  Theorem typed_adequacy xs body w (φ : outcome Id -> Prop) :
    (∀ δ, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜typed m γ δ heap extra Γ body Q⌝ ∗
      list_roots γ xs ∗ graph_runtime heap γ id extra w None ∗ evidence Γ w ∗
      (∀ after out, Q after out -∗ ⌜φ out⌝)) ->
    adequate (Λ := palladium m) NotStuck (Running xs body) (w,None) (λ out _, φ out).
  Proof.
    intros Hinit. apply typed_state_adequacy. iIntros (δ).
    iMod (Hinit δ) as (γ extra Γ Q Hnames Htyped) "(Hlocals & Hw & Htypes & Hpost)".
    iModIntro. iExists γ, extra, Γ, Q. iFrame. iSplit; first done. iSplit; first done.
    iIntros (after out) "_ HQ". by iApply "Hpost".
  Qed.
End Safety.
