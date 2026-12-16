From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Phases PhaseRuns StageJob PrimitiveJob ManagerJobs
  StatementSlots WithTail WithTailRuns.

(* A cleanup which only evaluates an expression discards its normal
   answer. A suite which executes a return overrides the earlier
   outcome. An exception escaping either cleanup wins. *)
Inductive cleanup_mode := ResumeExit | OverrideExit.

Section Outcomes.
  Context {W Id A E : Type}.
  Local Notation reason := (api_result A E).
  Local Notation output := (local_result Id A E).
  Variable mode : cleanup_mode.

  Definition choose_exit (prior current : reason) : reason :=
    match mode,current with
    | ResumeExit, Returned _ => prior
    | _,_ => current
    end.
  Definition final_slots (prior : reason) (current : output) : output :=
    (current.1, choose_exit prior current.2).

  Variable body : local_effect W Id A E.
  Variable cleanup : reason -> local_effect W Id A E.

  (* The cleanup receives the latest slots, including assignments
     before a failure. Its own assignments also survive on every exit. *)
  Definition guaranteed xs w out t :=
    ∃ ys prior mid current, body xs w (ys,prior) mid ∧
      cleanup prior ys mid current t ∧ out = final_slots prior current.

  Lemma guaranteed_layout :
    keeps_layout body -> (∀ prior, keeps_layout (cleanup prior)) ->
    keeps_layout guaranteed.
  Proof.
    intros Hb Hc xs w out t (ys & prior & mid & current & Hwork & Hafter & ->).
    change (length current.1 = length xs).
    rewrite (Hc _ _ _ _ _ Hafter). exact (Hb _ _ _ _ Hwork).
  Qed.
End Outcomes.

Section Machine.
  Context {W Id A E : Type}.
  Local Notation state := (W * option E)%type.
  Local Notation reason := (api_result A E).
  Local Notation output := (local_result Id A E).
  Local Notation work := (list Id -> sequential_job state output).
  Variable mode : cleanup_mode.

  (* The current indicator is clear while cleanup runs. The suspended
     outcome remains in control and indexes the cleanup's handler
     stack. Its pending indicator can be restored only at the end. *)
  Definition begin_finally (prior : reason) (σ : state) (_ : unit) (τ : state) :=
    σ.2 = pending prior ∧ τ = (σ.1,None).
  Definition end_finally prior current (σ : state) (out : output) (τ : state) :=
    σ.2 = local_pending current ∧ out = final_slots mode prior current ∧
      τ = (σ.1,local_pending out).

  Variable first : work.
  Variable last : reason -> work.
  Definition finally_job xs :=
    bind_job (first xs) (λ before,
      bind_job (primitive_job (begin_finally before.2)) (λ _,
        bind_job (last before.2 before.1) (λ current,
          primitive_job (end_finally before.2 current)))).

  Variable body : local_effect W Id A E.
  Variable cleanup : reason -> local_effect W Id A E.

  Theorem finally_exact xs w :
    job_effect (first xs) w None (body xs w) local_pending ->
    (∀ ys prior u, body xs w (ys,prior) u ->
       job_effect (last prior ys) u None (cleanup prior ys u) local_pending) ->
    job_effect (finally_job xs) w None (guaranteed mode body cleanup xs w) local_pending.
  Proof.
    intros Hb Hc out τ. rewrite /finally_job (bind_after _ _ _ _ _ _ Hb). split.
    - intros ([ys prior] & mid & Hbody & Htail).
      apply bind_finishes in Htail as ([] & ready & Hstart & Hnext).
      apply primitive_run in Hstart as [_ ->].
      apply (bind_after _ _ _ _ _ _ (Hc _ _ _ Hbody)) in Hnext as
        (current & t & Hcleanup & Hleave).
      apply primitive_run in Hleave as (_ & -> & ->).
      exists t. split; last done. by exists ys,prior,mid,current.
    - intros (t & (ys & prior & mid & current & Hbody & Hcleanup & ->) & ->).
      exists (ys,prior),mid. split; first done.
      apply bind_finishes. exists tt,(mid,None). split; first by apply primitive_run.
      apply (bind_after _ _ _ _ _ _ (Hc _ _ _ Hbody)).
      exists current,t. split; first done. by apply primitive_run.
  Qed.
End Machine.
