From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result ForkHooks PendingSignals ThreadIdentity
  Threads ThreadAPI StateLifecycle ThreadBootstrap.
Require SnakeEyes.Runtime.Signals.

Section SignalsAfterFork.
  Context {S O E : Type}.
  Variable signals : Signals.signal_model S O E.
  Local Notation state := (Signals.signal_state S).

  (* The child resets a tripped aggregate and its valid signal bits.
     Excludes a concurrent signal delivery during this particular step. *)
  Definition reset_pending (s : state) :=
    if Signals.tripped s then
      Signals.State (Signals.payload s) false
        (λ n, if Signals.valid signals n then false else Signals.requested s n)
    else s.

  Lemma reset_aggregate s : Signals.tripped (reset_pending s) = false.
  Proof. rewrite /reset_pending. by destruct (Signals.tripped s) eqn:Htrip. Qed.

  Lemma reset_bit s n :
    Signals.tripped s = true -> Signals.valid signals n = true ->
    Signals.requested (reset_pending s) n = false.
  Proof. intros Htrip Hvalid. by rewrite /reset_pending Htrip /= Hvalid. Qed.

  Lemma reset_interrupt s :
    Signals.tripped s = true -> Signals.occurred signals (reset_pending s) = false.
  Proof.
    intros Htrip. rewrite /Signals.occurred (reset_bit _ _ Htrip (Signals.sigint_valid signals)).
    by destruct (Signals.eligible signals _).
  Qed.

  Lemma reset_check s out after :
    pending_signal_check signals (reset_pending s) out after ->
    out = Returned tt /\ after = reset_pending s.
  Proof. by rewrite /pending_signal_check reset_aggregate. Qed.

  Context {W F V X : Type}.
  Variable model : fork_model W F V X.
  Variable project : W -> state.

  (* Subsequent interpreter teardown and hooks may set new flags. *)
  Lemma child_reset_witness copied after :
    (forall w cleared, stage model ResetSignals w cleared ->
      project cleared = reset_pending (project w)) ->
    recover model ChildFork copied after ->
    exists w cleared, stage model ResetSignals w cleared /\
      Signals.tripped (project cleared) = false /\
      forall out next, pending_signal_check signals (project cleared) out next ->
        out = Returned tt /\ next = project cleared.
  Proof.
    intros Hmodel Hrecover.
    destruct (resume_before_dispose model copied after Hrecover)
      as (? & ? & ? & _ & _ & Hstages & _).
    destruct Hstages as (? & _ & ? & _ & w & _ & cleared & Hreset & _).
    exists w, cleared. split; first done. rewrite (Hmodel _ _ Hreset).
    split; first apply reset_aggregate. by intros; apply reset_check.
  Qed.
End SignalsAfterFork.

Section ChildSchedule.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.

  (* Optional profile of the child at a quiescent point, with a fresh
     scheduler and registry. Cleanup can create threads in general. *)
  Definition quiet_child (t : T) (i : I) (w : W) :=
    schedule_of model w = initial_schedule (lock_domain model) worker t i /\
    phase ops w i = Some ReadyInterpreter /\
    outside_finalization (status_of model w i) /\
    usable_state model w t i /\
    (0 <= state_number model t)%Z /\ (0 <= interpreter_number model i)%Z.

  Lemma child_active t i w :
    quiet_child t i w -> active model worker ops t i w.
  Proof.
    intros (Hstart & Hready & Hrun & Husable & Hstate & Hinterp).
    by apply initial_active.
  Qed.

  Lemma sole_survivor t i w u v :
    quiet_child t i w -> current_state (schedule_of model w) u v ->
    u = worker /\ v = t.
  Proof. intros [Hs _]. rewrite Hs. by apply initial_current. Qed.
End ChildSchedule.
