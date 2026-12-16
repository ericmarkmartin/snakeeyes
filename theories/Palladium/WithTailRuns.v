From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Phases PhaseRuns StageJob ChainJob ManagerControl
  ManagerJobs ManagerEntry ManagerEntryRuns ManagerLeave StatementSlots WithTail.

Definition local_pending {Id A E} (out : local_result Id A E) := pending out.2.

Section Runs.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable unused : Id -> effect W A E.
  Variable body next : local_effect W Id A E.
  Variable old : option nat.
  Local Notation state := (W * option E)%type.
  Local Notation result := (local_result Id A E).
  Variable jobs : manager_jobs state Id A E.
  Variable run_body run_next : list Id -> sequential_job state result.
  Hypothesis Hjobs : manager_effects model unused jobs.
  Variable xs : list Id.
  Hypothesis Hbody : ∀ v w,
    job_effect (run_body (v::xs)) w None (body (v::xs) w) local_pending.
  Hypothesis Hnext : ∀ ys w, length ys = S (length xs) ->
    job_effect (run_next ys) w None (next ys w) local_pending.
  Hypothesis Hlength : keeps_layout body.

  Lemma after_body_exact saved ys r w out σ :
    length ys = S (length xs) ->
    job_finishes (after_body jobs run_next saved (ys,r)) (w,pending r) out σ <->
      ∃ a ready u, leave_context model saved r w a ready ∧
        after_leave next ys a ready out u ∧ σ = (u,local_pending out).
  Proof.
    intros Hlen. rewrite /after_body stage_finishes. split.
    - intros (a & mid & Hrun & Hafter).
      apply (leave_run model unused jobs Hjobs) in Hrun as (ready & Hl & ->).
      exists a,ready. destruct a as [[val|]|e].
      + destruct Hafter as [-> ->]. by exists ready.
      + apply (Hnext ys ready Hlen) in Hafter as (u & Hn & ->). by exists u.
      + destruct Hafter as [-> ->]. by exists ready.
    - intros (a & ready & u & Hl & Hn & ->). exists a,(ready,pending a).
      split; first by apply (leave_run model unused jobs Hjobs); exists ready.
      destruct a as [[val|]|e]; try by destruct Hn as [-> ->].
      apply (Hnext ys ready Hlen). by exists u.
  Qed.

  Lemma bound_job_exact saved v w :
    job_effect (bound_job jobs run_body run_next old (saved,v::xs)) w None
      (run_bound model body next old saved (v::xs) w) local_pending.
  Proof.
    intros out σ. rewrite /bound_job map_finishes. split.
    - intros (current & Hrun & ->).
      apply (bind_after _ _ _ _ _ _ (Hbody v w)) in Hrun as ([ys r] & mid & Hb & Hlast).
      apply (after_body_exact saved ys r _ _ _ (Hlength _ _ _ _ Hb)) in Hlast
        as (a & ready & u & Hl & Hn & ->).
      exists u. split; last done. by exists ys,r,mid,a,ready,current.
    - intros (u & (ys & r & mid & a & ready & current & Hb & Hl & Hn & ->) & ->).
      exists current. split; last done.
      apply (bind_after _ _ _ _ _ _ (Hbody v w)). exists (ys,r),mid. split; first done.
      apply (after_body_exact saved ys r _ _ _ (Hlength _ _ _ _ Hb)). by exists a,ready,u.
  Qed.

  Theorem scoped_exact acquire header w :
    job_effect header w None (acquire w) pending ->
    job_effect (scope_job jobs run_body run_next old header xs) w None
      (scoped_statement model body next old acquire xs w) local_pending.
  Proof.
    intros Hheader out σ. rewrite /scope_job stage_finishes.
    have Hsetup := chain_job_effect acquire (enter_context model) header (activation jobs)
      w Hheader (activation_exact model unused jobs Hjobs).
    split.
    - intros ([[saved v]|e] & mid & Henter & Hnext');
        apply Hsetup in Henter as (u & Henter & ->).
      + apply bound_job_exact in Hnext' as (t & Hscope & ->).
        exists t. split; last done. by exists (Returned (saved,v)),u.
      + destruct Hnext' as [-> ->]. exists u. split; last done. by exists (Raised e),u.
    - intros (t & ([[saved v]|e] & u & Henter & Hnext') & ->).
      + exists (Returned (saved,v)),(u,None). split.
        * apply Hsetup. by exists u.
        * apply bound_job_exact. by exists t.
      + destruct Hnext' as [-> ->]. exists (Raised e),(u,Some e). split; last done.
        apply Hsetup. by exists u.
  Qed.
End Runs.
