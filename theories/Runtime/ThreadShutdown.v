From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch StateLifecycle
  ThreadBootstrap.

Section Retirement.
  Context {I : Type} `{Countable Native, Countable T, Countable D, Countable I}.
  Variable domain : I -> D.
  Implicit Types (s after : schedule Native T I D) (m : gmap I interpreter_phase)
    (w : worker_id Native) (t u : T) (i j : I).

  (* Existing retired identities are allowed. The caller separately
     supplies the live registration and the ready interpreter claim. *)
  Definition quiescent s m t i :=
    (forall u j, state_interpreter s u = Some j -> u = t /\ j = i) /\
    (forall j p, m !! j = Some p -> j = i \/ p = RetiredInterpreter).

  Definition retire_current s w t i := retire_thread (detach_state domain s w i) t.

  Definition retired_runtime s m :=
    (forall t, state_interpreter s t = None) /\
    (forall i p, m !! i = Some p -> p = RetiredInterpreter) /\
    (forall w t, ~ current_state s w t) /\ (forall d t, ~ holds_lock s d t).

  Lemma initial_quiescent w t i :
    quiescent (initial_schedule domain w t i) {[i := ReadyInterpreter]} t i.
  Proof.
    split.
    - intros u j Hreg. destruct (proj1 (interpreter_registered _ _ _) Hreg) as (v & Hhome).
      destruct (initial_home domain w t i u _ Hhome) as [-> [= -> ->]]. done.
    - intros j p. rewrite lookup_singleton_Some. naive_solver.
  Qed.

  (* A completed visit can add tombstones without changing the set of
     surviving states. The worker and lock maps can change freely. *)
  Lemma quiescent_after_visit s m t i after u j :
    quiescent s m t i -> thread_homes after = <[u := None]> (thread_homes s) ->
    quiescent after (<[j := RetiredInterpreter]> m) t i.
  Proof.
    intros [Hstate Hinterpreter] Hhomes. split.
    - intros v k. rewrite /state_interpreter Hhomes.
      destruct (decide (v = u)) as [->|Hne]; first by rewrite lookup_insert_eq.
      rewrite lookup_insert_ne; first congruence. by apply Hstate.
    - intros k p. destruct (decide (k = j)) as [->|Hne].
      + rewrite lookup_insert_eq. intros [= <-]. by right.
      + rewrite lookup_insert_ne; first congruence. by apply Hinterpreter.
  Qed.

  Lemma retired_after_shutdown s m w t i :
    quiescent s m t i -> coherent_schedule domain (retire_current s w t i) ->
    retired_runtime (retire_current s w t i) (<[i := RetiredInterpreter]> m).
  Proof.
    intros [Hstate Hinterp] [Hcurrent Hlock].
    have Hnone : forall u, state_interpreter (retire_current s w t i) u = None.
    { intros u. rewrite /state_interpreter /retire_current /=.
      destruct (decide (u = t)) as [->|Hne]; first by rewrite lookup_insert_eq.
      rewrite lookup_insert_ne; first congruence.
      change (state_interpreter s u = None).
      destruct (state_interpreter s u) as [j|] eqn:Hj; last done.
      by destruct (Hstate _ _ Hj). }
    have Hidle : forall v u, ~ current_state (retire_current s w t i) v u.
    { intros v u Hattached. destruct (Hcurrent _ _ Hattached) as (j & _ & Hhome & _).
      have Hj : state_interpreter (retire_current s w t i) u = Some j.
      { apply interpreter_registered. by exists v. }
      by rewrite Hnone in Hj. }
    split; first done. split.
    - intros j p. destruct (decide (j = i)) as [->|Hne].
      + rewrite lookup_insert_eq. by intros [= <-].
      + rewrite lookup_insert_ne; first congruence. intros Hp. by destruct (Hinterp _ _ Hp).
    - split; first done. intros d u Hheld.
      destruct (Hlock _ _ Hheld) as (v & j & _ & Hrunning & _). exact (Hidle v u Hrunning).
  Qed.

  Lemma shutdown_worker s w t i :
    current_thread (retire_current s w t i) w = Some None /\
    lock_free (retire_current s w t i) (domain i) /\
    thread_homes (retire_current s w t i) !! t = Some None.
  Proof.
    split; first by apply current_detached, set_worker_here.
    split; by rewrite /lock_free /= lookup_insert_eq.
  Qed.
End Retirement.
