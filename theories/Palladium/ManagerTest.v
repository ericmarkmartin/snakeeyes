From stdpp Require Import countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Phases ManagerControl ManagerJobs.

(* All the other operations of this manager stay unchanged. *)
Definition install_test {State Id A E} (jobs : manager_jobs State Id A E)
    (test : E * Id -> sequential_job State (api_result bool E)) :=
  ManagerJobs (lookup_job jobs) (release_job jobs) (enter_job jobs)
    (block_job jobs) (exit_job jobs) test (restore_job jobs).

Lemma install_test_effects {W Slot A E} `{Countable Id} (model : context_model W Id Slot E)
    body jobs test :
  manager_effects (A:=A) model body jobs ->
  (∀ e obj w, job_effect (test (e,obj)) w None (test_exit_result model e obj w) pending) ->
  manager_effects model body (install_test jobs test).
Proof. intros [] Htest. constructor; done. Qed.
