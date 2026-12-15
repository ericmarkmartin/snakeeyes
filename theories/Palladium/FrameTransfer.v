From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution ReturnObject FrameLink FrameEmbedding.

Section Transfer.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context `{Hinv : !invGS Σ, !ghost_varG Σ bool,
    !ghost_varG Σ (machine_state (result_world W Id) Id),
    !ghost_varG Σ (machine_state W Id)}.
  Variable π δ ε : gname.
  Local Notation lang := (linked_machine m).
  Local Notation run := (linked_wp m π δ ε).
  Local Instance linkGS : irisGS lang Σ := linked_iris m π δ ε.

  Lemma linked_result out Φ : Φ out ⊢ run (linked_value out) Φ.
  Proof. exact (wp_value' (Λ := lang) NotStuck ⊤ Φ out). Qed.

  Lemma linked_wand p Φ Ψ :
    run p Φ -∗ (∀ out, Φ out -∗ Ψ out) -∗ run p Ψ.
  Proof. exact (wp_wand (Λ := lang) NotStuck ⊤ p Φ Ψ). Qed.

  Lemma linked_update p Φ : (|==> run p Φ) -∗ run p Φ.
  Proof.
    iIntros "H". iApply (fupd_wp (Λ := lang) NotStuck ⊤ p Φ). by iMod "H".
  Qed.

  (* The dormant caller token can be allocated before the callee
     starts. Its initial state is immaterial. Only delivery activates
     that frame, using the actual final world and indicator. *)
  Lemma deliver_wp w r next (initial : machine_state W Id) Φ :
    phase π false -∗ machine_token δ ((w,result_channel r),pending_error r) -∗
    ghost_var ε 1 initial -∗
    (phase π true -∗ machine_token ε (w,pending_error r) ==∗
      run (Caller (start_caller r next)) Φ) -∗
    run (Callee (Finished (result_status r)) next) Φ.
  Proof.
    iIntros "Hg Ht Hnew Hnext".
    iApply (wp_lift_step (Λ := lang) NotStuck ⊤ Φ (Callee (Finished (result_status r)) next));
      first done.
    iIntros ([σ|σ] ns κ κs nt) "[Hi Hstate]"; last first.
    { iDestruct (ghost_var_agree with "Hi Hg") as %Heq. discriminate. }
    iDestruct (ghost_var_agree with "Hstate Ht") as %->.
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
    { iPureIntro. exists [], (Caller (start_caller r next)), (inr (w,pending_error r)), [].
      split; first done. split; first done. apply Deliver. }
    iNext. iIntros (q τ forks [_ [-> Hstep]]) "_".
    destruct (deliver_unique m w r next q τ Hstep) as [-> ->].
    iMod (ghost_var_update_halves true with "Hi Hg") as "[Hi Hg]".
    iMod (ghost_var_update (w,pending_error r) with "Hnew") as "[HI Ht']".
    iMod ("Hnext" with "Hg Ht'") as "Hwp". iMod "Hclose" as "_". iModIntro.
    iFrame "Hwp". by iFrame.
  Qed.

  Definition delivers (P : W -> api_result Id Id -> iProp Σ) (status : outcome Id) :=
    (∃ w r, ⌜status = result_status r⌝ ∗
      machine_token δ ((w,result_channel r),pending_error r) ∗ P w r)%I.

  Theorem compose_frames p next P Φ (initial : machine_state W Id) :
    phase π false -∗ ghost_var ε 1 initial -∗
    program_wp (return_model m) δ p (delivers P) -∗
    (∀ w r, P w r -∗ machine_token ε (w,pending_error r) -∗
      program_wp m ε (start_caller r next) Φ) -∗
    run (Callee p next) (λ out, phase π true ∗ Φ out)%I.
  Proof.
    iIntros "Hg Hnew Hwp Hnext".
    iApply (link_callee m π δ ε p next with "Hg").
    iApply (program_wand with "Hwp"). iIntros (v) "H Hg".
    iDestruct "H" as (w r ->) "[Ht HP]".
    iApply (deliver_wp with "Hg Ht Hnew"). iIntros "Hg Ht". iModIntro.
    iApply (link_caller m π δ ε with "Hg").
    iPoseProof ("Hnext" with "HP Ht") as "Hwp".
    iApply (program_wand with "Hwp"). iIntros (out) "HΦ Hg".
    iApply linked_result. by iFrame.
  Qed.
End Transfer.
