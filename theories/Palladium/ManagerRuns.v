From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import PhaseRuns ManagerControl ManagerJobs ManagerLeave.

Section Runs.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable body : Id -> effect W A E.
  Variable jobs : manager_jobs (W * option E) Id A E.
  Hypothesis exact_jobs : manager_effects model body jobs.
  Local Notation path := (manager_path jobs).
  Local Notation route := (manager_route jobs).

  Definition after_capture (bound : api_result (Id * Id) E) w out τ :=
    match bound with
    | Returned (enter,saved) => path (CallEnter enter saved) w None out τ
    | Raised e => out = Raised e ∧ τ = (w,Some e)
    end.

  Lemma drop_manager_run x bound w out τ :
    path (DropManager x bound) w (pending bound) out τ <->
      ∃ u, drop_temporary model x (pending bound) w u ∧ after_capture bound u out τ.
  Proof.
    rewrite (job_path jobs (DropManager x bound) _ _ _ _
      (release_effect exact_jobs x w (pending bound))).
    destruct bound as [[f g]|e]; cbn [after_capture next_manager].
    - setoid_rewrite (route_next jobs). naive_solver.
    - setoid_rewrite (route_done jobs). naive_solver.
  Qed.

  Lemma capture_run x w out τ :
    path (BindEnter x) w None out τ <->
      ∃ bound u, capture model x w bound u ∧ after_capture bound u out τ.
  Proof.
    rewrite (job_path jobs (BindEnter x) _ _ _ _
      (lookup_effect exact_jobs EnterMethod x w)).
    split.
    - intros ([f|e] & m & Henter & Hrun).
      + apply (job_path jobs (BindExit x f) _ _ _ _
          (lookup_effect exact_jobs ExitMethod x m)) in Hrun as ([g|e] & n & Hexit & Hrun).
        * apply (drop_manager_run x (Returned (f,g))) in Hrun as (u & Hdrop & Hnext).
          exists (Returned (f,g)),u. split; last done. by econstructor; eauto.
        * apply (job_path jobs (DropUnusedEnter x f e) _ _ _ _
            (release_effect exact_jobs f n (Some e))) in Hrun as ([] & k & Hdf & Hrun).
          apply (drop_manager_run x (Raised e)) in Hrun as (u & Hdx & Hnext).
          exists (Raised e),u. split; last done. by eapply ExitLookupFailed; eauto.
      + apply (drop_manager_run x (Raised e)) in Hrun as (u & Hdx & Hnext).
        exists (Raised e),u. split; last done. by eapply EnterLookupFailed; eauto.
    - intros (bound & u & Hcapture & Hnext). destruct Hcapture.
      + exists (Raised e),mid. split; first done.
        apply (drop_manager_run x (Raised e)). by exists after.
      + exists (Returned enter),first. split; first done.
        apply (job_path jobs (BindExit x enter) _ _ _ _
          (lookup_effect exact_jobs ExitMethod x first)).
        exists (Raised e),mid. split; first done.
        apply (job_path jobs (DropUnusedEnter x enter e) _ _ _ _
          (release_effect exact_jobs enter mid (Some e))).
        exists tt,cleanup. split; first done.
        apply (drop_manager_run x (Raised e)). by exists after.
      + exists (Returned enter),first. split; first done.
        apply (job_path jobs (BindExit x enter) _ _ _ _
          (lookup_effect exact_jobs ExitMethod x first)).
        exists (Returned saved),mid. split; first done.
        apply (drop_manager_run x (Returned (enter,saved))). by exists ready.
  Qed.

  Definition after_enter (entered : api_result (Id * Id) E) w out τ :=
    match entered with
    | Returned (saved,value) => path (ExecuteBlock saved value) w None out τ
    | Raised e => out = Raised e ∧ τ = (w,Some e)
    end.

  Lemma enter_run x w out τ :
    path (BindEnter x) w None out τ <->
      ∃ entered u, enter_context model x w entered u ∧ after_enter entered u out τ.
  Proof.
    rewrite capture_run. split.
    - intros ([[f g]|e] & ready & Hbound & Hrun).
      + apply (job_path jobs (CallEnter f g) _ _ _ _
          (enter_effect exact_jobs f ready)) in Hrun as ([v|e] & m & Henter & Hrun).
        * exists (Returned (g,v)),m. split; last done. by eapply Entered; eauto.
        * apply (drop_error_run model body jobs exact_jobs g e) in Hrun as (u & Hd & Hnext).
          exists (Raised e),u. split; last done. by eapply EnterFailed; eauto.
      + exists (Raised e),ready. split; last done. by constructor.
    - intros (result & u & Hentered & Hrun). destruct Hentered.
      + by exists (Raised e),after.
      + exists (Returned (enter,saved)),ready. split; first done.
        apply (job_path jobs (CallEnter enter saved) _ _ _ _
          (enter_effect exact_jobs enter ready)).
        exists (Raised e),mid. split; first done.
        apply (drop_error_run model body jobs exact_jobs saved e). by exists after.
      + exists (Returned (enter,saved)),ready. split; first done.
        apply (job_path jobs (CallEnter enter saved) _ _ _ _
          (enter_effect exact_jobs enter ready)).
        by exists (Returned value),after.
  Qed.

  (* The world includes effects of any required cleanup. Compare
     complete state pairs so no assumptions about σ leak in. *)
  Theorem manager_run x w out σ :
    job_finishes (manager_program jobs x) (w,None) out σ <->
      ∃ u, with_context model body x w out u ∧ σ = (u,pending out).
  Proof.
    unfold manager_program. fold (path (BindEnter x) w None out σ).
    rewrite (enter_run x w). split.
    - intros ([[g v]|e] & m & Hentry & Hrun).
      + apply (job_path jobs (ExecuteBlock g v) _ _ _ _
          (block_effect exact_jobs v m)) in Hrun as (r & n & Hbody & Hrun).
        apply (leave_run model body jobs exact_jobs g r) in Hrun as (u & Hleave & ->).
        exists u. split; last done. by eapply RunBody; eauto.
      + destruct Hrun as [-> ->]. exists m. split; last done. by constructor.
    - intros (u & Hrun & ->). destruct Hrun.
      + by exists (Raised e),after.
      + exists (Returned (saved,value)),entered. split; first done.
        apply (job_path jobs (ExecuteBlock saved value) _ _ _ _
          (block_effect exact_jobs value entered)).
        exists reason,mid. split; first done.
        apply (leave_run model body jobs exact_jobs saved reason). by exists after.
  Qed.

  Theorem manager_equivalent x w :
    job_effect (manager_program jobs x) w None (with_context model body x w) pending.
  Proof. intros out σ. apply manager_run. Qed.
End Runs.
