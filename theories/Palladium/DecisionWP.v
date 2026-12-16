From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding Decision.

Section Prefix.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Context `{Hinv : !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation lang := (decision_machine m ask).
  Local Notation term := (decision_process Id Label F).
  Local Notation token := (machine_token (W := W) (Id := Id) δ).

  Local Instance decision_iris : irisGS lang Σ :=
    IrisG (Λ := lang) Hinv (λ σ _ _ _, token σ) (λ _, True%I) (λ _, 0)
      (λ _ _ _ _, fupd_intro _ _).

  Definition decision_wp (p : term) (Φ : outcome Id -> iProp Σ) :=
    (WP (p : expr lang) @ NotStuck; ⊤ {{ Φ }})%I.

  Lemma decision_update p Φ :
    (|==> decision_wp p Φ) -∗ decision_wp p Φ.
  Proof. iIntros "H". iApply (fupd_wp (Λ := lang) NotStuck ⊤ p Φ). by iMod "H". Qed.

  Lemma decision_wand p Φ Ψ :
    decision_wp p Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ decision_wp p Ψ.
  Proof. exact (wp_wand (Λ := lang) NotStuck ⊤ p Φ Ψ). Qed.

  (* Once control reaches a leaf, all remaining steps and the physical
     state interpretation are exactly those of an ordinary frame. *)
  Lemma wp_execute p Φ :
    program_wp m δ p Φ -∗ decision_wp (Executing p) Φ.
  Proof.
    iIntros "Hwp". iLöb as "IH" forall (p).
    iEval (rewrite /program_wp wp_unfold /wp_pre /=) in "Hwp".
    rewrite /decision_wp wp_unfold /wp_pre /=.
    destruct (finished p) as [v|] eqn:Hval; first done.
    iIntros (σ ns κ κs nt) "HI".
    iMod ("Hwp" $! σ ns κ κs nt with "HI") as "[%Hsafe Hstep]".
    iModIntro. iSplit.
    { iPureIntro. destruct Hsafe as (obs & q & τ & forks & -> & -> & Hstep).
      exists [], (Executing q), τ, []. split; first done. split; first done.
      by constructor. }
    iIntros (q τ forks [-> [-> Hstep]]) "Hcred".
    apply executing_step in Hstep as (next & -> & Hnext).
    iMod ("Hstep" $! next τ [] with "[] Hcred") as "H"; first done.
    iIntros "!>!>". iMod "H". iModIntro. iMod "H" as "(HI & Hwp & _)".
    iModIntro. iFrame "HI". iSplitL; last done. by iApply ("IH" with "Hwp").
  Qed.

  (* The runtime operation has to enable an actual step. Its Iris
     continuation covers every outcome, including errors with effects. *)
  Lemma wp_if_object xs zs test i x yes no Φ :
    xs !! i = Some x ->
    run (transition_binding δ (ask test)) x
      (λ r, decision_wp (decided xs zs yes no r) Φ) -∗
    decision_wp (Deciding xs zs test i yes no) Φ.
  Proof.
    iIntros (Hi) "H". iDestruct "H" as (w) "(Ht & %Hen & Hnext)".
    iApply (wp_lift_step (Λ := lang) NotStuck ⊤ Φ (Deciding xs zs test i yes no)); first done.
    iIntros (σ ns κ κs nt) "HI".
    iDestruct (ghost_var_agree with "HI Ht") as %->.
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
    { iPureIntro. destruct Hen as (r & after & Ha).
      exists [], (decided xs zs yes no r), (after,Effects.pending r), [].
      split; first done. split; first done. by eapply AskStep. }
    iNext. iIntros (q τ forks [_ [-> Hstep]]) "_".
    apply (deciding_step _ _ _ _ _ _ _ _ _ _ _ _ Hi) in Hstep as (r & after & Ha & -> & ->).
    iMod (ghost_var_update_halves (after,Effects.pending r) with "HI Ht") as "[HI Ht]".
    iMod ("Hnext" with "[] Ht") as "Hwp"; first done.
    iMod "Hclose" as "_". iModIntro. iFrame. done.
  Qed.
End Prefix.
