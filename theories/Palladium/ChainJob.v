From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseRuns PhaseWP ManagerJobs.

(* Operational counterpart of Runtime.Effects.chain. The first job
   may return the input that determines which second job to run.
   An exception skips that choice and leaves the indicator alone. *)
Section Chain.
  Context {State A B E : Type}.
  Variable first : sequential_job State (api_result A E).
  Variable second : A -> sequential_job State (api_result B E).
  Local Notation outcome := (api_result B E).

  Definition chain_answer (x : option A) :=
    match x with None => api_result A E | Some _ => outcome end.
  Definition chain_work (x : option A) : sequential_job State (chain_answer x) :=
    match x as t return sequential_job State (chain_answer t) with
    | None => first
    | Some a => second a
    end.
  Definition chain_next (x : option A) : chain_answer x -> outcome + option A :=
    match x as t return chain_answer t -> outcome + option A with
    | None => λ r, match r with Returned a => inr (Some a) | Raised e => inl (Raised e) end
    | Some _ => inl
    end.
  Definition chain_job := phase_job chain_answer chain_work chain_next None.

  Lemma chain_finishes σ r τ :
    job_finishes chain_job σ r τ <->
    ∃ reply mid, job_finishes first σ reply mid ∧
      match reply with
      | Returned a => job_finishes (second a) mid r τ
      | Raised e => r = Raised e ∧ τ = mid
      end.
  Proof.
    rewrite /chain_job phase_finishes. split.
    - intros ([a|e] & mid & Hrun & Hnext); last by exists (Raised e),mid.
      apply (phase_finishes chain_answer chain_work chain_next (Some a)) in Hnext
        as (v & u & Hlast & -> & ->). by exists (Returned a),mid.
    - intros ([a|e] & mid & Hrun & Hnext); last by exists (Raised e),mid.
      exists (Returned a),mid. split; first done.
      apply (phase_finishes chain_answer chain_work chain_next (Some a)). by exists r,τ.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.

  Lemma wp_chain_job Φ :
    job_wp δ first (λ r, match r with
      | Returned a => job_wp δ (second a) Φ
      | Raised e => Φ (Raised e)
      end) -∗ job_wp δ chain_job Φ.
  Proof.
    iIntros "H". iApply (wp_phase_job chain_answer chain_work chain_next δ None).
    iApply (sequential_wand with "H"). iIntros ([a|e]) "H".
    - iApply (wp_phase_job chain_answer chain_work chain_next δ (Some a)).
      iApply (sequential_wand with "H"). iIntros (v) "H". by iApply sequential_done.
    - by iApply sequential_done.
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
