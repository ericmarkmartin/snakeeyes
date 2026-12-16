From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Phases PhaseRuns ManagerControl.

(* Exact completed effects for a concrete implementation. The WP
   theorem is independent of these converses. In particular an
   overapproximating contract need not realize every listed outcome. *)
Definition job_effect {W E R} (j : sequential_job (W * option E) R)
    (w : W) (err : option E) (action : R -> W -> Prop) (indicator : R -> option E) :=
  ∀ r σ, job_finishes j (w,err) r σ <->
    ∃ u, action r u ∧ σ = (u,indicator r).

Section Model.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable body : Id -> effect W A E.
  Local Notation state := (W * option E)%type.
  Local Notation tag := (manager_phase Id A E).
  Variable jobs : manager_jobs state Id A E.

  Record manager_effects := ManagerEffects {
    lookup_effect which x w :
      job_effect (lookup_job jobs (which,x)) w None (bind_method model which x w) pending;
    release_effect x w err :
      job_effect (release_job jobs x) w err (λ _, drop_temporary model x err w) (λ _, err);
    enter_effect f w : job_effect (enter_job jobs f) w None (invoke_enter model f w) pending;
    block_effect v w : job_effect (block_job jobs v) w None (body v w) pending;
    exit_effect f r w :
      job_effect (exit_job jobs (f,r)) w (pending r)
        (invoke_exit model f (exit_args model w r) w) pending;
    verdict_effect e obj w :
      job_effect (verdict_job jobs (e,obj)) w None (test_exit_result model e obj w) pending;
    restore_effect f e v w :
      let err := pending (@resolve_exception A E e v) in
      job_effect (restore_job jobs (f,e,v)) w (pending v)
        (λ _, finish_handling model f e err w) (λ _, err)
  }.

  Definition manager_path phase w err out τ :=
    job_finishes (manager_part jobs phase) (w,err) out τ.

  Definition manager_route choice w err out τ :=
    route_result manager_answer (manager_work jobs) next_manager choice (w,err) out τ.

  Lemma job_path (phase : tag) w err action finish :
    job_effect (manager_work jobs phase) w err action finish ->
    ∀ out τ, manager_path phase w err out τ <->
      ∃ reply u, action reply u ∧ manager_route (next_manager phase reply) u (finish reply) out τ.
  Proof.
    intros Hj out τ. unfold manager_path, manager_part. rewrite phase_finishes. split.
    - intros (r & σ & Hrun & Hnext). apply Hj in Hrun as (u & Hreply & ->).
      by exists r,u.
    - intros (r & u & Hreply & Hnext). exists r,(u,finish r). split; last done.
      apply Hj. by exists u.
  Qed.

  Lemma route_next (phase : tag) w err out τ :
    manager_route (inr phase) w err out τ <-> manager_path phase w err out τ.
  Proof. by reflexivity. Qed.

  Lemma route_done result w err out τ :
    manager_route (inl result) w err out τ <-> out = result ∧ τ = (w,err).
  Proof. by reflexivity. Qed.
End Model.
Arguments lookup_effect {W Slot A E Id _ _ model body jobs} _.
Arguments release_effect {W Slot A E Id _ _ model body jobs} _.
Arguments enter_effect {W Slot A E Id _ _ model body jobs} _.
Arguments block_effect {W Slot A E Id _ _ model body jobs} _.
Arguments exit_effect {W Slot A E Id _ _ model body jobs} _.
Arguments verdict_effect {W Slot A E Id _ _ model body jobs} _.
Arguments restore_effect {W Slot A E Id _ _ model body jobs} _.
