From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle.

(* An initial one-thread configuration, also useful after successful
   child-process recovery. The binding chooses the worker generation. *)
Section Initial.
  Context {I : Type} `{Countable Native, Countable T, Countable D}.
  Variable domain : I -> D.
  Implicit Types (w u : worker_id Native) (t v : T) (i : I).

  Definition initial_schedule w t i : schedule Native T I D :=
    Schedule {[native_id w := WorkerSlot (generation w) (WorkerAttached t)]}
      {[t := Some (ThreadHome w i)]} {[domain i := Some t]}.

  Lemma initial_running w t i :
    running_state domain (initial_schedule w t i) w t i.
  Proof.
    rewrite /running_state /current_state /worker_at /registered /holds_lock /=.
    by rewrite !lookup_singleton_eq.
  Qed.

  Lemma initial_current w t i u v :
    current_state (initial_schedule w t i) u v -> u = w /\ v = t.
  Proof.
    destruct w as [n g], u as [m k]. rewrite /current_state /worker_at /= lookup_singleton_Some.
    by intros [-> [= -> ->]].
  Qed.

  Lemma initial_home w t i v home :
    thread_homes (initial_schedule w t i) !! v = Some home ->
    v = t /\ home = Some (ThreadHome w i).
  Proof. rewrite /= lookup_singleton_Some. naive_solver. Qed.

  Lemma initial_coherent w t i :
    coherent_schedule domain (initial_schedule w t i).
  Proof.
    split.
    - intros u v Hattached. destruct (initial_current _ _ _ _ _ Hattached) as [-> ->].
      exists i. apply initial_running.
    - intros d v. rewrite /holds_lock /= lookup_singleton_Some.
      intros [<- [= <-]]. exists w, i. split; first done. apply initial_running.
  Qed.
End Initial.

Section Initialization.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.

  Lemma initial_active t i w :
    schedule_of model w = initial_schedule (lock_domain model) worker t i ->
    phase ops w i = Some ReadyInterpreter ->
    outside_finalization (status_of model w i) ->
    usable_state model w t i ->
    (0 <= state_number model t)%Z -> (0 <= interpreter_number model i)%Z ->
    active model worker ops t i w.
  Proof.
    intros Hstart Hready Hrun Hlive Ht Hi.
    rewrite /active /attached_thread /usable_thread Hstart.
    split; last done. split; last by apply initial_running.
    split; first by apply initial_coherent.
    split; first done. split; first done. split; last done.
    by rewrite /registered /= lookup_singleton_eq.
  Qed.
End Initialization.
