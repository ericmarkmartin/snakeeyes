From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import PhaseRuns ManagerControl ManagerJobs.

Section Runs.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable body : Id -> effect W A E.
  Variable jobs : manager_jobs (W * option E) Id A E.
  Hypothesis exact_jobs : manager_effects model body jobs.
  Local Notation path := (manager_path jobs).
  Local Notation route := (manager_route jobs).

  Lemma drop_error_run saved e w out τ :
    path (DropOnError saved e) w (Some e) out τ <->
      ∃ u, drop_temporary model saved (Some e) w u ∧ out = Raised e ∧ τ = (u, Some e).
  Proof.
    rewrite (job_path jobs (DropOnError saved e) _ _ _ _ (release_effect exact_jobs saved w (Some e))).
    cbn [next_manager]. setoid_rewrite (route_done jobs). naive_solver.
  Qed.

  Lemma restore_run saved e verdict w out τ :
    path (RestoreScope saved e verdict) w (pending verdict) out τ <->
      ∃ u, finish_handling model saved e (pending (@resolve_exception A E e verdict)) w u ∧
        out = resolve_exception e verdict ∧ τ = (u, pending out).
  Proof.
    rewrite (job_path jobs (RestoreScope saved e verdict) _ _ _ _
      (restore_effect exact_jobs saved e verdict w)).
    cbn [next_manager]. setoid_rewrite (route_done jobs). naive_solver.
  Qed.

  Lemma normal_run saved obj a w out τ :
    path (ReleaseExit saved obj a) w None out τ <->
      ∃ u v, drop_temporary model saved None w u ∧ drop_temporary model obj None u v ∧
        out = Returned (Completed a) ∧ τ = (v,None).
  Proof.
    rewrite (job_path jobs (ReleaseExit saved obj a) _ _ _ _
      (release_effect exact_jobs saved w None)).
    cbn [next_manager]. setoid_rewrite (route_next jobs).
    setoid_rewrite (job_path jobs (ReleaseReply obj a) _ _ _ _
      (release_effect exact_jobs obj _ None)).
    cbn [next_manager]. setoid_rewrite (route_done jobs). naive_solver.
  Qed.

  Lemma finish_run saved reason reply w out τ :
    route (next_manager (CallExit saved reason) reply) w (pending reply) out τ <->
      ∃ u, finish_exit model saved reason reply w out u ∧ τ = (u,pending out).
  Proof.
    destruct reason as [a|e],reply as [obj|err];
      cbn [next_manager pending finish_exit]; rewrite route_next.
    - rewrite normal_run. naive_solver.
    - rewrite drop_error_run. naive_solver.
    - rewrite (job_path jobs (TestReply saved e obj) _ _ _ _
        (verdict_effect exact_jobs e obj w)).
      cbn [next_manager]. setoid_rewrite (route_next jobs).
      setoid_rewrite restore_run. naive_solver.
    - rewrite restore_run. naive_solver.
  Qed.

  Lemma leave_run saved reason w out τ :
    path (CallExit saved reason) w (pending reason) out τ <->
      ∃ u, leave_context model saved reason w out u ∧ τ = (u,pending out).
  Proof.
    rewrite (job_path jobs (CallExit saved reason) _ _ _ _
      (exit_effect exact_jobs saved reason w)).
    setoid_rewrite finish_run. unfold leave_context. naive_solver.
  Qed.
End Runs.
