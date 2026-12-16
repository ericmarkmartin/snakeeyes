From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import PhaseRuns StageJob ChainJob
  ManagerControl ManagerJobs ManagerEntry.

Section Activation.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable body : Id -> effect W A E.
  Variable jobs : manager_jobs (W * option E) Id A E.
  Hypothesis exact_jobs : manager_effects model body jobs.
  Local Notation pair := (api_result (Id * Id) E).

  Lemma release_pair_runs x (answer : pair) w out σ :
    job_finishes (release_pair jobs x answer) (w,pending answer) out σ <->
      ∃ u, drop_temporary model x (pending answer) w u ∧
        out = answer ∧ σ = (u,pending answer).
  Proof.
    rewrite /release_pair map_finishes. split.
    - intros ([] & Hdrop & ->).
      apply (release_effect exact_jobs) in Hdrop as (u & Hdrop & ->). by exists u.
    - intros (u & Hdrop & -> & ->). exists tt. split; last done.
      apply (release_effect exact_jobs). by exists u.
  Qed.

  Lemma capture_exact x w :
    job_effect (capture_job jobs x) w None (capture model x w) pending.
  Proof.
    intros out σ.
    rewrite /capture_job (bind_after _ _ _ _ _ _ (lookup_effect exact_jobs EnterMethod x w)).
    split.
    - intros ([f|e] & m & Hfirst & Hnext).
      + apply (bind_after _ _ _ _ _ _ (lookup_effect exact_jobs ExitMethod x m)) in Hnext
          as ([g|e] & n & Hexit & Hnext).
        * apply release_pair_runs in Hnext as (u & Hd & -> & ->).
          exists u. split; last done. by eapply Captured; eauto.
        * apply (bind_after _ _ _ _ _ _ (release_effect exact_jobs f n (Some e))) in Hnext
            as ([] & mid & Hf & Hnext).
          apply release_pair_runs in Hnext as (u & Hx & -> & ->).
          exists u. split; last done. by eapply ExitLookupFailed; eauto.
      + apply release_pair_runs in Hnext as (u & Hx & -> & ->).
        exists u. split; last done. by eapply EnterLookupFailed; eauto.
    - intros (u & Hcap & ->). destruct Hcap.
      + exists (Raised e),mid. split; first done.
        apply release_pair_runs. by exists after.
      + exists (Returned enter),first. split; first done.
        apply (bind_after _ _ _ _ _ _ (lookup_effect exact_jobs ExitMethod x first)).
        exists (Raised e),mid. split; first done.
        apply (bind_after _ _ _ _ _ _ (release_effect exact_jobs enter mid (Some e))).
        exists tt,cleanup. split; first done. apply release_pair_runs. by exists after.
      + exists (Returned enter),first. split; first done.
        apply (bind_after _ _ _ _ _ _ (lookup_effect exact_jobs ExitMethod x first)).
        exists (Returned saved),mid. split; first done. apply release_pair_runs. by exists ready.
  Qed.

  Lemma activation_exact x w :
    job_effect (activation jobs x) w None (enter_context model x w) pending.
  Proof.
    intros out σ. rewrite /activation chain_finishes. split.
    - intros ([[f saved]|e] & mid & Hcapture & Hnext);
        apply capture_exact in Hcapture as (ready & Hcap & ->).
      + apply stage_finishes in Hnext as (r & u & Hcall & Hnext).
        apply (enter_effect exact_jobs) in Hcall as (after & Henter & ->).
        destruct r as [v|e].
        * destruct Hnext as [-> ->]. exists after. split; last done. by eapply Entered; eauto.
        * apply release_pair_runs in Hnext as (t & Hdrop & -> & ->).
          exists t. split; last done. by eapply EnterFailed; eauto.
      + destruct Hnext as [-> ->]. exists ready. split; last done. by constructor.
    - intros (u & Henter & ->). destruct Henter.
      + exists (Raised e),(after,Some e). split; last done.
        apply capture_exact. by exists after.
      + exists (Returned (enter,saved)),(ready,None). split.
        * apply capture_exact. by exists ready.
        * apply stage_finishes. exists (Raised e),(mid,Some e). split.
          -- apply (enter_effect exact_jobs). by exists mid.
          -- apply release_pair_runs. by exists after.
      + exists (Returned (enter,saved)),(ready,None). split.
        * apply capture_exact. by exists ready.
        * apply stage_finishes. exists (Returned value),(after,None). split; last done.
          apply (enter_effect exact_jobs). by exists after.
  Qed.
End Activation.
