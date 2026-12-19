From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects InvocationProgram ExtendedProgram
  EvalScene ExtendedScene CheckedTrace EvaluationErrors.
From SnakeEyes.Iris Require Import GraphTransition RegisteredReply RegisteredRequired
  InvocationProgram ExtendedProgram GraphIndicator.
Require SnakeEyes.Iris.ExtendedExample SnakeEyes.Iris.CheckedExample.

(* These proof obligations use only the availability of identities.
   Reuse the callback program over an alternative graph. Accesses that
   observe a particular class still need the new descriptor. *)
Section Pool.
  Context {S A : Type} `{Countable Id}.
  Variable h h' : object_heap Id.
  Hypothesis keep : ∀ x,live h x -> live h' x.

  Lemma preserve_reply {X Y} item (read : X -> S -> api_result Y Id * S) :
    RegisteredReply.ready h item read -> RegisteredReply.ready h' item read.
  Proof.
    intros Hok a s. specialize (Hok a s).
    unfold available in *. destruct (CacheProgram.target item (read a s).1); auto.
  Qed.

  Lemma preserve_invocation (c : InvocationProgram.callbacks S A Id) :
    InvocationProgram.supported c h -> InvocationProgram.supported c h'.
  Proof.
    intros [Hbuild Hprepare Hresume]. constructor; by apply preserve_reply.
  Qed.

  Lemma preserve_extended (c : ExtendedProgram.callbacks S A Id) :
    ExtendedProgram.supported c h -> ExtendedProgram.supported c h'.
  Proof.
    intros [Hd Hb Hn Hf]. constructor; [by apply preserve_reply..|by apply preserve_invocation].
  Qed.

  Lemma preserve_report (diagnose : S -> Id * S) :
    RegisteredRequired.ready h diagnose -> RegisteredRequired.ready h' diagnose.
  Proof. intros Hlive s. by apply keep. Qed.
End Pool.

Lemma safe : ExtendedProgram.supported ExtendedScene.services diagnostic_pool.
Proof. exact (preserve_extended _ _ stays_live _ ExtendedExample.safe). Qed.

Lemma reporter : RegisteredRequired.ready diagnostic_pool diagnose.
Proof. exact (preserve_report _ _ stays_live _ CheckedExample.memory_live). Qed.

Lemma class_of_pending e c :
  (e,c) ∈ error_types -> pending_class diagnostic_pool e = c.
Proof.
  intros Hin. destruct (class_of_error e c Hin) as [He _].
  by rewrite /pending_class He.
Qed.
