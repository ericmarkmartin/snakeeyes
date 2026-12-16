From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import EffectProgram CacheProgram Ledger.

(* A destructor can consume a reference or a non-object ticket. The
   latter changes callback state without touching the object ledger. *)
Section Drop.
  Context {S A : Type} `{Countable Id}.
  Variable item : A -> option Id.
  Variable release : A -> option Id -> S -> S.

  Definition roots (a : A) : gmultiset Id :=
    match item a with Some x => {[+ x +]} | None => ∅ end.
  Definition counted a err (w : world S Id) :=
    (release a err w.1,match item a with Some x => w.2 ∖ {[+ x +]} | None => w.2 end).

  Lemma consume :
    consumes roots (EffectProgram.released release) (EffectProgram.released counted).
  Proof.
    intros a err s rs t ts. rewrite /EffectProgram.released /counted /roots /=.
    destruct (item a) as [x|].
    - split.
      + intros [= -> ->]. split; [done|multiset_solver].
      + intros [-> ->]. f_equal. multiset_solver.
    - rewrite right_id. by split; [intros [= -> ->]|intros [-> ->]].
  Qed.
End Drop.

Lemma cache_drop {S : Type} `{Countable Id} (p : CacheProgram.program S Id) :
  counted Some (dispose p) = CacheProgram.released p.
Proof. done. Qed.
