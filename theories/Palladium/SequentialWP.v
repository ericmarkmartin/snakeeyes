From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import Lockstep TokenAdequacy.

(* Lifting for a single sequential interpreter. The state can include
   both a runtime world and an indicator for the current exception. *)
Section Lifting.
  Context {T V S : Type}.
  Variable m : sequential T V S.
  Context `{!invGS Σ, !ghost_varG Σ S}.
  Variable δ : gname.
  Local Notation lang := (sequential_language m).
  Local Notation token := (ghost_var δ (1/2) (A := S)).
  Local Instance sequential_iris : irisGS lang Σ := token_iris lang Σ δ.

  Definition sequential_wp (p : T) (Φ : V -> iProp Σ) :=
    (WP (p : expr lang) @ NotStuck; ⊤ {{ Φ }})%I.

  Lemma sequential_wand p Φ Ψ :
    sequential_wp p Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ sequential_wp p Ψ.
  Proof. exact (wp_wand (Λ := lang) NotStuck ⊤ p Φ Ψ). Qed.

  Lemma sequential_update p Φ :
    (|==> sequential_wp p Φ) -∗ sequential_wp p Φ.
  Proof. iIntros "H". iApply (fupd_wp (Λ := lang) NotStuck ⊤ p Φ). by iMod "H". Qed.

  Lemma sequential_done v Φ :
    Φ v -∗ sequential_wp (result_term m v) Φ.
  Proof. iIntros "H". by iApply (wp_value' (Λ := lang) NotStuck ⊤ Φ v). Qed.

  (* A recursive call assumption becomes available in the
     continuation only after a real machine step. *)
  Lemma sequential_lift_later p σ Φ :
    (∃ q τ, advance m p σ q τ) ->
    token σ -∗ ▷ (∀ q τ, ⌜advance m p σ q τ⌝ -∗ token τ ==∗ sequential_wp q Φ) -∗
    sequential_wp p Φ.
  Proof.
    iIntros ([q [τ Hmove]]) "Hstate Hstep".
    have Hred : reducible (Λ := lang) p σ by exists [], q, τ, [].
    iApply (wp_lift_step (Λ := lang) NotStuck ⊤ Φ p).
    { exact (reducible_not_val _ _ Hred). }
    iIntros (σ0 ns κ κs nt) "HI".
    iDestruct (ghost_var_agree with "HI Hstate") as %->.
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit; first done.
    iNext. iIntros (next after forks Hstep) "_".
    destruct Hstep as (_ & -> & Hstep).
    iMod (ghost_var_update_halves after with "HI Hstate") as "[HI Hstate]".
    iMod ("Hstep" with "[] Hstate") as "Hwp"; first done.
    iMod "Hclose" as "_". iModIntro. iFrame. done.
  Qed.

  Lemma sequential_lift p σ Φ :
    (∃ q τ, advance m p σ q τ) ->
    token σ -∗ (∀ q τ, ⌜advance m p σ q τ⌝ -∗ token τ ==∗ sequential_wp q Φ) -∗
    sequential_wp p Φ.
  Proof.
    iIntros (Henabled) "Ht Hstep".
    iApply (sequential_lift_later _ _ _ Henabled with "Ht"). by iNext.
  Qed.
End Lifting.
