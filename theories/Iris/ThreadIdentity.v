From iris.base_logic.lib Require Import ghost_var.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity.

(* A client holds a share across a call that must stay outside
   finalization. The implementation has to account for all live
   shares before starting shutdown. A one-time observation that the
   process is running would be insufficient for a blocking operation. *)
Section Lifetime.
  Context `{!ghost_varG Σ execution_stage}.
  Implicit Types (κ process interpreter : gname) (stage : execution_stage)
    (q : Qp) (status : run_status).

  Definition phase_control κ stage : iProp Σ := ghost_var κ (1/2) stage.
  Definition running_share κ q : iProp Σ := ghost_var κ q Serving.

  Definition status_control process interpreter status : iProp Σ :=
    (phase_control process (process_stage status) ∗
      phase_control interpreter (interpreter_stage status))%I.

  Definition running_guard process interpreter q : iProp Σ :=
    (running_share process q ∗ running_share interpreter q)%I.

  Global Instance running_guard_fractional process interpreter :
    Fractional (running_guard process interpreter).
  Proof. unfold running_guard, running_share. apply _. Qed.

  Global Instance running_guard_as_fractional process interpreter q :
    AsFractional (running_guard process interpreter q) (running_guard process interpreter) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_stage : ⊢ |==> ∃ κ, phase_control κ Serving ∗ running_share κ (1/2).
  Proof.
    iMod (ghost_var_alloc Serving) as (κ) "[Hs Hq]". iModIntro. iExists κ. by iFrame.
  Qed.

  Lemma new_status :
    ⊢ |==> ∃ process interpreter, status_control process interpreter (RunStatus Serving Serving) ∗
      running_guard process interpreter (1/2).
  Proof.
    iMod new_stage as (process) "[Hprocess Hp]". iMod new_stage as (interpreter) "[Hinterp Hi]".
    iModIntro. iExists process, interpreter. by iFrame.
  Qed.

  Lemma guarded_status process interpreter status q :
    status_control process interpreter status -∗ running_guard process interpreter q -∗
    ⌜outside_finalization status⌝.
  Proof.
    iIntros "[Hs Hi] [Hp Hq]". iSplit.
    - iApply (ghost_var_agree with "Hs Hp").
    - iApply (ghost_var_agree with "Hi Hq").
  Qed.

  Lemma shutdown_excludes_share κ q :
    phase_control κ Serving -∗ running_share κ (1/2) -∗ running_share κ q -∗ False.
  Proof.
    iIntros "Hs Hreserve Hq". rewrite /phase_control /running_share.
    iCombine "Hs Hreserve" as "Hfull".
    iDestruct (ghost_var_valid_2 with "Hfull Hq") as %[Hle _].
    iPureIntro. by apply Qp.not_add_le_l in Hle.
  Qed.

  Lemma begin_finalization κ :
    phase_control κ Serving -∗ running_share κ (1/2) ==∗ ghost_var κ 1 Finalizing.
  Proof.
    iIntros "Hs Hq". iMod (ghost_var_update_halves Finalizing with "Hs Hq") as "[Hs Hq]".
    iModIntro. by iFrame.
  Qed.

  Lemma finish_finalization κ :
    ghost_var κ 1 Finalizing ==∗ ghost_var κ 1 Finalized.
  Proof. apply ghost_var_update. Qed.

  Lemma guard_excludes_process_shutdown process interpreter status q :
    status_control process interpreter status -∗ running_guard process interpreter q -∗
    running_share process (1/2) -∗ False.
  Proof.
    iIntros "Hs Hguard Hreserve". iDestruct (guarded_status with "Hs Hguard") as %[H _].
    iDestruct "Hs" as "[Hp _]". iDestruct "Hguard" as "[Hq _]". rewrite H.
    iApply (shutdown_excludes_share with "Hp Hreserve Hq").
  Qed.

  Lemma guard_excludes_interpreter_shutdown process interpreter status q :
    status_control process interpreter status -∗ running_guard process interpreter q -∗
    running_share interpreter (1/2) -∗ False.
  Proof.
    iIntros "Hs Hguard Hreserve". iDestruct (guarded_status with "Hs Hguard") as %[_ H].
    iDestruct "Hs" as "[_ Hi]". iDestruct "Hguard" as "[_ Hq]". rewrite H.
    iApply (shutdown_excludes_share with "Hi Hreserve Hq").
  Qed.
End Lifetime.
