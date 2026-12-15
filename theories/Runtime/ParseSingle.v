From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseSchedule
  ParseObjects ParseObjectSchedule.

(* The compatibility entry point counts format units but, on its only
   nonempty success path, hands the object itself to the first unit. *)
Definition bounds minimum count := Pattern minimum (count - minimum) 0.
Definition plan {O} minimum count (input : option O) :=
  ParseArgs.single (bounds minimum count) input.

Lemma plan_cases {O} n count (arg : option O) :
  n <= count ->
  plan n count arg =
    match count,n,arg with
    | 0,_,None => accepted []
    | 0,_,Some _ | 1,1,None => rejected WrongCount
    | 1,1,Some x => accepted [x]
    | _,_,_ => rejected OldStyle
    end.
Proof.
  intros H. rewrite /plan /ParseArgs.single /bounds /arity /positional /=.
  replace (n + (count - n) + 0) with count by lia.
  destruct n as [|[|n]],count as [|[|k]],arg; try done; lia.
Qed.

Lemma plan_bound {O} n count (arg : option O) :
  n <= count -> length (writes (plan n count arg)) <= count.
Proof.
  intros H. rewrite plan_cases //.
  destruct count as [|[|k]],n as [|[|n]],arg; simpl; lia.
Qed.

Section Single.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Local Notation diagnose := (raise (arguments m)).

  Definition parse n us arg :=
    scheduled m diagnose us (plan n (length us) arg).

  Definition safe permit n us arg :=
    schedule_safe m us permit (plan n (length us) arg).

  Lemma convert a x w r after :
    parse 1 [a] (Some x) w r after <->
    exists out, advance m a x w out after /\ r = single out.
  Proof. rewrite /parse plan_cases // dense. apply convert_one. Qed.

  Lemma safe_one permit a x w :
    safe permit 1 [a] (Some x) w <-> permit a x w.
  Proof. split; [by intros [Ha _]|by intros Ha; split]. Qed.

  Lemma empty w r after :
    parse 0 [] None w r after <->
    r = Answer [] (Returned tt) /\ after = w.
  Proof.
    rewrite /parse plan_cases // dense. split.
    - intros (ps & out & mid & H & Hend & ->). by inversion H; subst.
    - intros [-> ->]. exists [],(Returned tt),w. split; [constructor|done].
  Qed.

  Lemma invalid n us arg w why r after :
    plan n (length us) arg = rejected why ->
    parse n us arg w r after <->
      exists e, diagnose why w e after /\ r = before_first (length us) e.
  Proof. intros H. by rewrite /parse H empty_diagnostic. Qed.

  Lemma obsolete n us arg w r after :
    n <= length us -> (1 < length us \/ n = 0 /\ length us = 1) ->
    parse n us arg w r after <->
      exists e, diagnose OldStyle w e after /\ r = before_first (length us) e.
  Proof.
    intros H Hbounds. apply invalid. rewrite plan_cases //.
    destruct (length us) as [|[|k]],n as [|[|n]],arg; try done; lia.
  Qed.

  Lemma missing a w r after :
    parse 1 [a] None w r after <->
      exists e, diagnose WrongCount w e after /\ r = before_first 1 e.
  Proof. by apply invalid. Qed.
End Single.

Theorem single_equiv {W O E} (ops : parser W O E) n count arg w r after :
  n <= count ->
  parse (objects ops) n (repeat tt count) arg w r after <->
    exists out, ParseArgs.parse ops SingleInput (bounds n count) arg w out after /\
      r = pad count out.
Proof.
  intros H. rewrite /parse object_schedule; rewrite repeat_length; first by apply plan_bound.
  done.
Qed.
