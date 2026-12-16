From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseRuns PhaseWP ManagerJobs.

(* Route any first result, including an exception, either to a
   terminal answer or to the job indexed by an explicit saved value.
   Routing takes one step and does not change the machine state. *)
Section Route.
  Context {State A Index B : Type}.
  Variable first : sequential_job State A.
  Variable second : Index -> sequential_job State B.
  Variable select : A -> B + Index.

  Definition stage_answer (x : option Index) :=
    match x with None => A | Some _ => B end.
  Definition stage_work (x : option Index) : sequential_job State (stage_answer x) :=
    match x as t return sequential_job State (stage_answer t) with
    | None => first
    | Some i => second i
    end.
  Definition stage_next (x : option Index) : stage_answer x -> B + option Index :=
    match x as t return stage_answer t -> B + option Index with
    | None => λ a, match select a with inl b => inl b | inr i => inr (Some i) end
    | Some _ => inl
    end.
  Definition stage_job := phase_job stage_answer stage_work stage_next None.

  Lemma stage_finishes σ r τ :
    job_finishes stage_job σ r τ <->
    ∃ a mid, job_finishes first σ a mid ∧
      match select a with
      | inl b => r = b ∧ τ = mid
      | inr i => job_finishes (second i) mid r τ
      end.
  Proof.
    rewrite /stage_job phase_finishes. split.
    - intros (a & mid & Hrun & Hnext). exists a,mid. split; first done.
      cbn [stage_next] in Hnext. destruct (select a) as [b|i]; first done.
      apply (phase_finishes stage_answer stage_work stage_next (Some i)) in Hnext
        as (v & u & Hlast & -> & ->). done.
    - intros (a & mid & Hrun & Hnext). exists a,mid. split; first done.
      cbn [stage_next]. destruct (select a) as [b|i]; first done.
      apply (phase_finishes stage_answer stage_work stage_next (Some i)). by exists r,τ.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.

  Lemma wp_stage_job Φ :
    job_wp δ first (λ a, match select a with
      | inl b => Φ b
      | inr i => job_wp δ (second i) Φ
      end) -∗ job_wp δ stage_job Φ.
  Proof.
    iIntros "H". iApply (wp_phase_job stage_answer stage_work stage_next δ None).
    iApply (sequential_wand with "H"). iIntros (a) "H".
    cbn [stage_next]. destruct (select a) as [b|i]; first by iApply sequential_done.
    iApply (wp_phase_job stage_answer stage_work stage_next δ (Some i)).
    iApply (sequential_wand with "H"). iIntros (v) "H". by iApply sequential_done.
  Qed.
End Route.

(* The unconditional version takes every answer, so the second job
   must explicitly account for the pending indicator. *)
Section Bind.
  Context {State A B : Type}.
  Variable first : sequential_job State A.
  Variable second : A -> sequential_job State B.
  Definition bind_job := stage_job first second inr.

  Lemma bind_finishes σ r τ :
    job_finishes bind_job σ r τ <->
    ∃ a mid, job_finishes first σ a mid ∧ job_finishes (second a) mid r τ.
  Proof. exact (stage_finishes first second inr σ r τ). Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Lemma wp_bind_job δ Φ :
    job_wp δ first (λ a, job_wp δ (second a) Φ) -∗ job_wp δ bind_job Φ.
  Proof. exact (wp_stage_job first second inr δ Φ). Qed.
End Bind.

Lemma bind_after {W E A B} (first : sequential_job (W * option E) A)
    (second : A -> sequential_job (W * option E) B) w e action finish :
  job_effect first w e action finish -> ∀ r τ,
  job_finishes (bind_job first second) (w,e) r τ <->
  ∃ a u, action a u ∧ job_finishes (second a) (u,finish a) r τ.
Proof.
  intros H r τ. rewrite bind_finishes. split.
  - intros (a & mid & Hfirst & Hnext). apply H in Hfirst as (u & Ha & ->). by exists a,u.
  - intros (a & u & Ha & Hnext). exists a,(u,finish a). split; last done. apply H. by exists u.
Qed.

Section Map.
  Context {State A B : Type}.
  Variable first : sequential_job State A.
  Variable f : A -> B.

  (* This selector always completes. The second job has no input. *)
  Definition map_job := stage_job first (λ i : Empty_set, match i with end)
    (λ a, inl (f a)).
  Lemma map_finishes σ r τ :
    job_finishes map_job σ r τ <-> ∃ a, job_finishes first σ a τ ∧ r = f a.
  Proof.
    rewrite /map_job stage_finishes. split.
    - intros (a & mid & Hrun & Hr & ->). by exists a.
    - intros (a & Hrun & Hr). by exists a,τ.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Lemma wp_map_job δ Φ :
    job_wp δ first (λ a, Φ (f a)) -∗ job_wp δ map_job Φ.
  Proof. exact (wp_stage_job first (λ i : Empty_set, match i with end) (λ a, inl (f a)) δ Φ). Qed.
End Map.
