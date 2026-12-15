From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Runtime Require Import EffectLoop.

(* A worker reads owned references until exhaustion. The cursor tracks
   the partial construction. Insertion consumes both the cursor and the
   incoming occurrence even if the append fails. On a read failure the
   worker itself still owns the cursor and must cancel it. *)
Record array_worker (W O M N C A E : Type) := ArrayWorker {
  seed : N -> effect W C E;
  read : O -> M -> effect W (option O) E;
  store : C -> O -> effect W C E;
  finish : C -> effect W A E;
  cancel : C -> E -> W -> W -> Prop
}.
Arguments ArrayWorker {W O M N C A E} _ _ _ _ _.
Arguments seed {W O M N C A E} _.
Arguments read {W O M N C A E} _.
Arguments store {W O M N C A E} _.
Arguments finish {W O M N C A E} _.
Arguments cancel {W O M N C A E} _.

Section Drain.
  Context {W O M N C A E : Type}.
  Variable m : array_worker W O M N C A E.
  Variable it : O.
  Variable token : M.
  Local Notation next := (read m it token).
  Implicit Types (w mid after : W) (c d : C) (x : O) (err : E).

  Inductive step c w : api_result (C + A) E -> W -> Prop :=
  | Yield x mid d after :
      next w (Returned (Some x)) mid -> store m c x mid (Returned d) after ->
      step c w (Returned (inl d)) after
  | Exhausted mid v after :
      next w (Returned None) mid -> finish m c mid (Returned v) after ->
      step c w (Returned (inr v)) after
  | ReadError err mid after :
      next w (Raised err) mid -> cancel m c err mid after ->
      step c w (Raised err) after
  | StoreError x mid err after :
      next w (Returned (Some x)) mid -> store m c x mid (Raised err) after ->
      step c w (Raised err) after
  | FinishError mid err after :
      next w (Returned None) mid -> finish m c mid (Raised err) after ->
      step c w (Raised err) after.

  Definition drain := iterate step.
  Definition build n := chain (seed m n) drain.

  (* Evidence carried to each operation is indexed by the current
     cursor and world, even if a callback just replaced the destination. *)
  Variable admitted : O -> M -> N -> W -> Prop.
  Inductive active : C -> W -> Prop :=
  | Started n w c mid :
      admitted it token n w -> seed m n w (Returned c) mid -> active c mid
  | Continued c w d mid :
      active c w -> step c w (Returned (inl d)) mid -> active d mid.

  Lemma accepted c w d mid :
    step c w (Returned (inl d)) mid <->
    exists x after, next w (Returned (Some x)) after /\ store m c x after (Returned d) mid.
  Proof.
    split; first by intros H; inversion H; subst; eauto.
    intros (x & after & Hread & Hstore). eapply Yield; eassumption.
  Qed.

  Lemma completed c w v after :
    drain c w (Returned v) after -> active c w ->
    exists last before mid, active last before /\
      next before (Returned None) mid /\ finish m last mid (Returned v) after.
  Proof.
    intros Hrun. remember (Returned v) as out eqn:Hout. revert Hout.
    induction Hrun; intros Hout Hstart; last discriminate.
    - apply IHHrun; first done. eapply Continued; eassumption.
    - injection Hout as ->. inversion H; subst. eauto 7.
  Qed.
End Drain.
