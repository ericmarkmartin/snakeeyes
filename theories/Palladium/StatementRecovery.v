From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Phases PhaseRuns StageJob PrimitiveJob ManagerJobs
  StatementSlots WithTail WithTailRuns.

(* Bare except. The handler sees the post-failure local vector and
   world. Both results of the handler escape without another catch
   in this same statement. There is no implicit exception variable. *)
Section Meaning.
  Context {W Id A E : Type}.
  Variable body : local_effect W Id A E.
  Variable handler : E -> local_effect W Id A E.

  Definition attempt xs w (out : local_result Id A E) t :=
    ∃ ys r u, body xs w (ys,r) u ∧
      match r with
      | Returned _ => out = (ys,r) ∧ t = u
      | Raised e => handler e ys u out t
      end.

  Lemma attempt_layout :
    keeps_layout body -> (∀ e, keeps_layout (handler e)) -> keeps_layout attempt.
  Proof.
    intros Hb Hh xs w out t (ys & [v|e] & u & H & Htail).
    - destruct Htail as [-> ->]. by eapply Hb.
    - rewrite (Hh e _ _ _ _ Htail). exact (Hb _ _ _ _ H).
  Qed.
End Meaning.

Section Control.
  Context {W Id A E : Type}.
  Local Notation state := (W * option E)%type.
  Local Notation result := (local_result Id A E).
  Local Notation work := (sequential_job state result).

  (* Pending indicates propagation. The caught object is passed in
     the index of the handler job, separate from that indicator.
     Leaving the handler does not overwrite any new exception. *)
  Definition catch_indicator e (σ : state) (_ : unit) (τ : state) :=
    σ.2 = Some e ∧ τ = (σ.1,None).
  Definition leave_indicator (answer : result) (σ : state) (r : result) (τ : state) :=
    σ.2 = local_pending answer ∧ r = answer ∧ τ = σ.

  Variable first : list Id -> work.
  Variable recover : E -> list Id -> work.
  Definition recovery_job (arg : E * list Id) :=
    bind_job (primitive_job (catch_indicator arg.1)) (λ _,
      bind_job (recover arg.1 arg.2) (λ out, primitive_job (leave_indicator out))).
  Definition route_error (r : result) : result + (E * list Id) :=
    match r.2 with Returned _ => inl r | Raised e => inr (e,r.1) end.
  Definition attempt_job xs := stage_job (first xs) recovery_job route_error.

  Variable body : local_effect W Id A E.
  Variable handler : E -> local_effect W Id A E.

  Lemma recovery_run e ys w :
    job_effect (recover e ys) w None (handler e ys w) local_pending ->
    job_effect (recovery_job (e,ys)) w (Some e) (handler e ys w) local_pending.
  Proof.
    intros Hhandler r τ. rewrite /recovery_job bind_finishes. split.
    - intros ([] & mid & Henter & Hnext).
      apply primitive_run in Henter as [_ ->].
      apply (bind_after _ _ _ _ _ _ Hhandler) in Hnext as (a & u & Hr & Hl).
      apply primitive_run in Hl as (_ & -> & ->). by exists u.
    - intros (u & Hr & ->). exists tt,(w,None). split; first by apply primitive_run.
      apply (bind_after _ _ _ _ _ _ Hhandler). exists r,u. split; first done.
      by apply primitive_run.
  Qed.

  Theorem attempt_exact xs w :
    job_effect (first xs) w None (body xs w) local_pending ->
    (∀ ys e u, body xs w (ys,Raised e) u ->
      job_effect (recover e ys) u None (handler e ys u) local_pending) ->
    job_effect (attempt_job xs) w None (attempt body handler xs w) local_pending.
  Proof.
    intros Hb Hh out σ. rewrite /attempt_job stage_finishes. split.
    - intros ([ys r] & mid & Hfirst & Hnext).
      apply Hb in Hfirst as (u & Hbody & ->). destruct r as [v|e].
      + destruct Hnext as [-> ->]. exists u. split; last done. by exists ys,(Returned v),u.
      + apply (recovery_run e ys u (Hh _ _ _ Hbody)) in Hnext as (t & Hhandler & ->).
        exists t. split; last done. by exists ys,(Raised e),u.
    - intros (t & (ys & r & u & Hbody & Hnext) & ->).
      exists (ys,r),(u,pending r). split; first by apply Hb; exists u.
      destruct r as [v|e].
      + by destruct Hnext as [-> ->].
      + apply (recovery_run e ys u (Hh _ _ _ Hbody)). by exists t.
  Qed.
End Control.
