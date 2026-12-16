From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Modules ImportCache
  CacheProgram CacheProfile CacheRunner CacheLedger CachePlain CachePair HookFetch OnFailure
  RequiredRead DiscardThen RemovalProgram EvaluationLedger ModuleEvaluation.

Record callbacks (S Id : Type) := {
  table : CacheProgram.program S Id;
  spelling : S -> Id -> option text;
  cleanup : RemovalProgram.callbacks S Id;
  eval : Id * Id -> EffectProgram.program S Id Id;
  absent : Id -> S -> Id * S
}.
Arguments table {S Id} _.
Arguments spelling {S Id} _.
Arguments cleanup {S Id} _.
Arguments eval {S Id} _.
Arguments absent {S Id} _.

Section Runner.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation p := (table c).
  Local Notation reg := (CachePlain.plain p (spelling c)).
  Local Notation q := (CacheProfile.profile p).
  Local Notation removal := (cleanup c).
  Local Notation W := (world S Id).

  Definition public : profile S Id Id := {|
    evaluate := λ a,related (eval c a);
    remove := ModuleRemoval.remove (RemovalProgram.plain p removal);
    read := ImportCache.find reg;
    missing := λ name,reported (absent c name);
    release := release_value (module_ops reg)
  |}.

  Definition counted : profile W Id Id := {|
    evaluate := observe Some (eval c) (λ _,None);
    remove := RemovalProgram.handler p removal;
    read := ImportCache.find q;
    missing := λ name,reported (counted_error (absent c name));
    release := release_value (module_ops q)
  |}.

  Lemma linked : links public counted.
  Proof.
    constructor.
    - intros a. exact (track_answer Some (eval c) a).
    - apply track_handler.
    - apply track_find.
    - intros k. exact (track_reject (absent c k)).
    - apply consume_one.
  Qed.

  Definition checked (a : parameters Id) :=
    run_failure (eval c a.2) (RemovalProgram.recover p removal a.1).
  Definition lookup key :=
    run_read (CachePair.project (CacheRunner.read p key)) (absent c key).
  Definition run (a : parameters Id) := run_after (checked a) (dispose p) (lookup a.1).

  Lemma lookup_ok key :
    implements (required (ImportCache.find reg key) (missing public key)) (lookup key).
  Proof.
    apply required_ok. intros s. exact (find_plain p (spelling c) key s ∅).
  Qed.

  Theorem run_ok a : implements (execute public a) (run a).
  Proof.
    apply follow_ok; last apply lookup_ok.
    apply failure_ok; [apply related_ok|apply RemovalProgram.recover_ok].
  Qed.

  Corollary failed a s old u :
    eval c a.2 s = (Raised old,u) ->
    run a s = let r := RemovalProgram.recover p removal a.1 old u in (Raised r.1,r.2).
  Proof.
    intros Hbad. by rewrite /run /run_after /checked /run_failure /EffectProgram.bind Hbad.
  Qed.

  Corollary refreshed a s x u :
    eval c a.2 s = (Returned x,u) -> run a s = lookup a.1 (dispose p x None u).
  Proof.
    intros Hok. by rewrite /run /run_after /checked /run_failure /EffectProgram.bind Hok.
  Qed.
End Runner.
