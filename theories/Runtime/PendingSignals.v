From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects ThreadIdentity ThreadAPI PendingCalls.
Require SnakeEyes.Runtime.Signals.

Section SignalPass.
  Context {W O E : Type}.
  Variable signals : Signals.signal_model W O E.
  Local Notation state := (Signals.signal_state W).

  (* handle_signals calls _PyErr_CheckSignalsTstate directly. The
     public PyErr_CheckSignals entry can additionally run scheduled GC. *)
  Definition pending_signal_check : effect state unit E := λ s out after,
    if Signals.tripped s then
      Signals.scan signals (Signals.current_frame signals (Signals.payload s))
        (seq 1 (Signals.maximum signals)) (Signals.global s false) out after
    else succeed tt s out after.

  Lemma direct_check s out after :
    Signals.eligible signals (Signals.payload s) = true ->
    Signals.gc_scheduled signals (Signals.payload s) = false ->
    Signals.check signals s out after <-> pending_signal_check s out after.
  Proof.
    intros Heligible Hgc. rewrite /Signals.check /Signals.preparatory_gc Hgc.
    split; first by intros [ready [-> Hstep]]; rewrite Heligible in Hstep.
    intros Hstep. exists s. by rewrite Heligible.
  Qed.

  Lemma pending_signal_rescheduled s e after :
    pending_signal_check s (Raised e) after -> Signals.tripped after = true.
  Proof.
    rewrite /pending_signal_check. destruct (Signals.tripped s); last by intros [Hbad _].
    intros Hscan. by apply Signals.scan_failed in Hscan; destruct Hscan.
  Qed.

  Context {F A Internal I : Type} `{Countable Native, Countable T, Countable D, EqDecision I}.
  Variable threads : thread_model W Native T I D.
  Variable worker main_worker : worker_id Native.
  Variable t : T.
  Variable i main_interpreter : I.
  Variable busy : state -> bool.
  Variable enter : state -> state -> Prop.
  Variable leave : option E -> state -> state -> Prop.
  Variable internal : queue_model state Internal E.
  Variable public : queue_model state (F * A) E.

  Definition scheduled_pending : pending_model state F A Internal E :=
    PendingModel (λ s, attached_thread threads worker t i (Signals.payload s))
      (λ _, bool_decide (worker = main_worker /\ i = main_interpreter))
      pending_signal_check busy enter leave internal public.

  Lemma eligible_callback s :
    callback_ready scheduled_pending s ->
    attached_thread threads worker t i (Signals.payload s) /\
      worker = main_worker /\ i = main_interpreter /\ busy s = true.
  Proof.
    intros [Hattached [Hmain Hbusy]]. simpl in Hmain.
    apply bool_decide_eq_true in Hmain. naive_solver.
  Qed.

  Lemma interrupted_pending s e after :
    worker = main_worker -> i = main_interpreter ->
    pending_signal_check s (Raised e) after ->
    make_pending scheduled_pending s (Raised e) after /\ Signals.tripped after = true.
  Proof.
    intros Hw Hi Hsignal. split; last by eapply pending_signal_rescheduled.
    apply signal_before_guard; last done. simpl. by apply bool_decide_eq_true.
  Qed.
End SignalPass.
