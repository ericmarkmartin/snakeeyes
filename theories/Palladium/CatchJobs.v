From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Phases PhaseRuns StageJob ChainJob PrimitiveJob
  ManagerJobs StatementSlots WithTailRuns CatchDecision.

(* Evaluate a target in the handler frame, validate its result and
   consume it. Only an ordinary boolean decision selects a branch.
   Failure of the expression skips validation and both branches. *)
Section Choice.
  Context {W Id : Type}.
  Variable policy : catch_policy W Id.
  Variable active : Id.
  Variable target : list Id -> effect W Id Id.
  Variable choose : bool -> local_effect W Id Id Id.
  Local Notation output := (local_result Id Id Id).
  Local Notation state := (W * option Id)%type.

  Definition test_catch xs := chain (target xs) (decide_catch policy active).
  Definition select_catch xs w (out : output) t :=
    ∃ decision mid, test_catch xs w decision mid ∧
    match decision with
    | Returned yes => choose yes xs mid out t
    | Raised e => out = (xs,Raised e) ∧ t = mid
    end.

  Definition check_target x (σ : state) r (τ : state) :=
    σ.2 = None ∧ decide_catch policy active x σ.1 r τ.1 ∧ τ.2 = pending r.
  Definition decision_job x := primitive_job (check_target x).

  Lemma decision_exact x w :
    job_effect (decision_job x) w None (decide_catch policy active x w) pending.
  Proof.
    intros r [t err]. rewrite /decision_job primitive_run /check_target /=. split.
    - intros (_ & H & ->). by exists t.
    - by intros (u & H & [= -> ->]).
  Qed.

  Variable evaluate : list Id -> sequential_job state (api_result Id Id).
  Variable arms : bool -> list Id -> sequential_job state output.
  Definition check_job xs := chain_job (evaluate xs) decision_job.
  Definition enter_arm (xs : list Id) (r : api_result bool Id) : output + bool :=
    match r with Returned b => inr b | Raised e => inl (xs,Raised e) end.
  Definition select_job xs := stage_job (check_job xs) (λ b, arms b xs) (enter_arm xs).

  Lemma check_exact xs w :
    job_effect (evaluate xs) w None (target xs w) pending ->
    job_effect (check_job xs) w None (test_catch xs w) pending.
  Proof. intros H. apply chain_job_effect; first done. apply decision_exact. Qed.

  Lemma select_exact xs w :
    job_effect (evaluate xs) w None (target xs w) pending ->
    (∀ b u, job_effect (arms b xs) u None (choose b xs u) local_pending) ->
    job_effect (select_job xs) w None (select_catch xs w) local_pending.
  Proof.
    intros He Ha out τ. rewrite /select_job stage_finishes.
    have Hcheck := check_exact xs w He. split.
    - intros ([b|e] & mid & H & Hnext); apply Hcheck in H as (u & Htest & ->).
      + apply (Ha b u) in Hnext as (t & Hrun & ->).
        exists t. split; last done. by exists (Returned b),u.
      + destruct Hnext as [-> ->]. exists u. split; last done. by exists (Raised e),u.
    - intros (t & ([b|e] & u & Htest & Hnext) & ->).
      + exists (Returned b),(u,None). split.
        * apply Hcheck. by exists u.
        * apply (Ha b u). by exists t.
      + destruct Hnext as [-> ->]. exists (Raised e),(u,Some e).
        split; last done. apply Hcheck. by exists u.
  Qed.
End Choice.
