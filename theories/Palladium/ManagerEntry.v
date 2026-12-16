From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseWP PhaseRuns StageJob
  ChainJob ManagerControl ManagerJobs.

(* Expose the saved method and bound value as the answer to entry.
   A caller that resumes after successful suppression can keep this
   value without recovering it from the manager or running entry twice. *)
Section Control.
  Context {State Id A E : Type}.
  Variable jobs : manager_jobs State Id A E.
  Local Notation pair := (api_result (Id * Id) E).
  Definition release_pair x (r : pair) := map_job (release_job jobs x) (λ _, r).
  Definition capture_job x :=
    bind_job (lookup_job jobs (EnterMethod,x)) (λ entry,
      match entry with
      | Raised e => release_pair x (Raised e)
      | Returned f => bind_job (lookup_job jobs (ExitMethod,x)) (λ exit,
          match exit with
          | Returned saved => release_pair x (Returned (f,saved))
          | Raised e => bind_job (release_job jobs f) (λ _, release_pair x (Raised e))
          end)
      end).
  Definition enter_saved (p : Id * Id) :=
    stage_job (enter_job jobs p.1) (λ e, release_pair p.2 (Raised e))
      (λ r, match r with Returned v => inl (Returned (p.2,v)) | Raised e => inr e end).
  Definition activation x := chain_job (capture_job x) enter_saved.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.
  Local Notation drop := (job_binding δ (release_job jobs)).
  Local Notation lookup := (job_binding δ (lookup_job jobs)).
  Local Notation call := (job_binding δ (enter_job jobs)).
  Local Notation prepare := (capture_binding drop lookup).

  Lemma wp_capture_job x Φ :
    run prepare x Φ -∗ job_wp δ (capture_job x) Φ.
  Proof.
    iIntros "H". iApply wp_bind_job.
    iApply (sequential_wand with "H"). iIntros ([f|e]) "H".
    - iApply wp_bind_job. iApply (sequential_wand with "H"). iIntros ([saved|e]) "H".
      + by iApply wp_map_job.
      + iApply wp_bind_job. iApply (sequential_wand with "H"). iIntros ([]) "H".
        by iApply wp_map_job.
    - by iApply wp_map_job.
  Qed.

  Lemma wp_activation x Φ :
    run (enter_binding prepare call drop) x Φ -∗ job_wp δ (activation x) Φ.
  Proof.
    iIntros "H". iApply wp_chain_job. iApply wp_capture_job.
    iApply (run_wand prepare with "H"). iIntros ([[f saved]|e]) "H"; last done.
    iApply wp_stage_job. iApply (sequential_wand with "H"). iIntros ([v|e]) "H"; first done.
    by iApply wp_map_job.
  Qed.
End Control.
