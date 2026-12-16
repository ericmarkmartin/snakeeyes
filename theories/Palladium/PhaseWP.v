From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Lockstep TokenAdequacy SequentialWP SequentialEmbedding Phases.

Section Binding.
  Context {State : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.
  Definition job_wp {R} (j : sequential_job State R) :=
    sequential_wp (job_machine j) δ (job_start j).

  Definition job_binding {A R} (jobs : A -> sequential_job State R) : binding Σ A R.
  Proof.
    refine {| run := λ a, job_wp (jobs a) |}.
    intros a. apply sequential_wand.
  Defined.
End Binding.
Arguments job_wp {State Σ _ _} δ {R} _.
Arguments job_binding {State Σ _ _} δ {A R} _.

Section Composition.
  Context {State Label Out : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Variable answer : Label -> Type.
  Variable job : ∀ tag, sequential_job State (answer tag).
  Variable next : ∀ tag, answer tag -> Out + Label.
  Variable δ : gname.
  Local Notation m := (phase_machine answer job next).
  Local Notation lang := (sequential_language m).
  Local Notation inner tag := (job_machine (job tag)).
  Local Notation wp := (sequential_wp m δ).
  Local Instance phase_iris : irisGS lang Σ := token_iris lang Σ δ.

  Lemma wp_phase_return tag reply Φ :
    ▷ wp (dispatch_phase answer job (next tag reply)) Φ -∗
    wp (InPhase tag (result_term (inner tag) reply)) Φ.
  Proof.
    iIntros "H".
    iApply (wp_lift_step (Λ:=lang) NotStuck ⊤ Φ _); first done.
    iIntros (σ ns κ κs nt) "HI". iApply fupd_mask_intro; first set_solver.
    iIntros "Hclose". iSplit.
    { iPureIntro. exists [], (dispatch_phase answer job (next tag reply)), σ, [].
      split; first done. split; first done. by apply phase_return. }
    iNext. iIntros (q τ forks [_ [-> Hstep]]) "_".
    apply (phase_return answer job next) in Hstep as [-> ->].
    iMod "Hclose" as "_". iModIntro. iFrame. done.
  Qed.

  (* The administrative transition is real even if a job is already
     a value. It guards an induction hypothesis for cyclic protocols. *)
  Theorem wp_phase tag Φ :
    job_wp δ (job tag) (λ r, ▷ wp (dispatch_phase answer job (next tag r)) Φ) -∗
    wp (phase_start answer job tag) Φ.
  Proof.
    iIntros "H". iApply (sequential_bind _ _ _ δ _ Φ (phase_context _ _ _ tag)).
    iApply (sequential_wand with "H"). iIntros (v) "H". by iApply wp_phase_return.
  Qed.

  Theorem wp_phase_job tag Φ :
    job_wp δ (job tag) (λ r, wp (dispatch_phase answer job (next tag r)) Φ) -∗
    wp (phase_start answer job tag) Φ.
  Proof.
    iIntros "H". iApply wp_phase. iApply (sequential_wand with "H").
    by iIntros (v) "H"; iNext.
  Qed.
End Composition.
