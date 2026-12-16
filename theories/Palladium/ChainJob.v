From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseRuns PhaseWP ManagerJobs StageJob.

(* Operational counterpart of Runtime.Effects.chain. The first job
   may return the input that determines which second job to run.
   An exception skips that choice and leaves the indicator alone. *)
Section Chain.
  Context {State A B E : Type}.
  Variable first : sequential_job State (api_result A E).
  Variable second : A -> sequential_job State (api_result B E).
  Local Notation outcome := (api_result B E).

  Definition chain_select (r : api_result A E) : outcome + A :=
    match r with Returned a => inr a | Raised e => inl (Raised e) end.
  Definition chain_answer := @stage_answer (api_result A E) A outcome.
  Definition chain_work := stage_work first second.
  Definition chain_next := stage_next chain_select.
  Definition chain_job := stage_job first second chain_select.

  Lemma chain_finishes σ r τ :
    job_finishes chain_job σ r τ <->
    ∃ reply mid, job_finishes first σ reply mid ∧
      match reply with
      | Returned a => job_finishes (second a) mid r τ
      | Raised e => r = Raised e ∧ τ = mid
      end.
  Proof.
    rewrite /chain_job stage_finishes.
    split; intros (a & mid & H & Hnext); exists a,mid; split; first done; by destruct a.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.

  Lemma wp_chain_job Φ :
    job_wp δ first (λ r, match r with
      | Returned a => job_wp δ (second a) Φ
      | Raised e => Φ (Raised e)
      end) -∗ job_wp δ chain_job Φ.
  Proof.
    iIntros "H". iApply wp_stage_job.
    iApply (sequential_wand with "H"). by iIntros ([a|e]) "H".
  Qed.
End Chain.

Theorem chain_job_effect {W A B E}
    (before : effect W A E) (next : A -> effect W B E) first second w :
  job_effect first w None (before w) pending ->
  (∀ x u, job_effect (second x) u None (next x u) pending) ->
  job_effect (chain_job first second) w None (chain before next w) pending.
Proof.
  intros Hfirst Hsecond r τ. rewrite chain_finishes. split.
  - intros ([a|e] & mid & Hrun & Hnext); apply Hfirst in Hrun as (v & H1 & ->).
    + apply (Hsecond a v) in Hnext as (u & H2 & ->).
      exists u. split; last done. by exists (Returned a),v.
    + destruct Hnext as [-> ->]. exists v. split; last done. by exists (Raised e),v.
  - intros (u & ([a|e] & v & H1 & H2) & ->).
    + exists (Returned a),(v,None). split.
      * apply Hfirst. by exists v.
      * apply (Hsecond a v). by exists u.
    + destruct H2 as [-> ->]. exists (Raised e),(v,Some e). split; last done.
      apply Hfirst. by exists v.
Qed.
