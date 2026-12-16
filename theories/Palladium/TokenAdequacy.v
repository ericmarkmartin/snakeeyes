From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.

(* A language can pass the state through the program using one half
   of a ghost variable. At exit, agreement with the state interpretation
   identifies the concrete heap and pending exception. *)
Section Token.
  Variable Λ : language.
  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ (state Λ)}.

  Local Instance token_iris `{Hinv : !invGS Σ} (δ : gname) : irisGS Λ Σ :=
    IrisG (Λ := Λ) Hinv (λ σ _ _ _, ghost_var δ (1/2) σ) (λ _, True%I)
      (λ _, 0) (λ _ _ _ _, fupd_intro _ _).

  Definition token_wp `{!invGS Σ} δ (p : expr Λ) (Φ : val Λ -> iProp Σ) :=
    let _ := token_iris δ in (WP p @ NotStuck; ⊤ {{ Φ }})%I.

  Theorem token_adequacy (p : expr Λ) (σ : state Λ)
      (φ : val Λ -> state Λ -> Prop) :
    (∀ `{!invGS Σ} δ, ghost_var δ (1/2) σ -∗
      token_wp δ p (λ v, ∃ τ, ghost_var δ (1/2) τ ∗ ⌜φ v τ⌝)%I) ->
    adequate (Λ := Λ) NotStuck p σ φ.
  Proof.
    intros Hprogram. apply adequate_alt.
    intros threads final [n [κs Hsteps]]%erased_steps_nsteps.
    eapply (wp_strong_adequacy Σ Λ _ _ _ _ _ _ _ _ (λ _, 0)); last done.
    iIntros (Hinv). iMod (ghost_var_alloc σ) as (δ) "[HI Hstate]".
    iPoseProof (Hprogram Hinv δ with "Hstate") as "Hwp".
    iExists (λ σ _ _ _, ghost_var δ (1/2) σ),
      [(λ v, ∃ τ, ghost_var δ (1/2) τ ∗ ⌜φ v τ⌝)%I], (λ _, True%I),
      (λ _ _ _ _, fupd_intro _ _).
    iModIntro. simpl. iFrame "HI Hwp".
    iIntros (initial forks -> _ Hsafe) "HI Hpost _".
    iApply fupd_mask_intro_discard; first done. iSplit; last done.
    iDestruct (big_sepL2_cons_inv_r with "Hpost") as (e tail ->) "[He Htail]".
    iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
    iIntros (out rest [= -> <-]).
    iEval (rewrite to_of_val /=) in "He".
    iDestruct "He" as (τ) "[Ht %Hφ]".
    iDestruct (ghost_var_agree with "HI Ht") as %->. done.
  Qed.
End Token.
