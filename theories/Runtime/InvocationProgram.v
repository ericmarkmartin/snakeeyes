From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Evaluation
  ScopedCall CacheProgram CacheLedger RegisteredDrop EvalBuiltins EvalStages
  EvalProgram EvalInvocation.

Record callbacks (S A Id : Type) := {
  construct : descriptor Id -> EffectProgram.program S Id Id;
  prepare : setup Id -> EffectProgram.program S A Id;
  resume : A -> EffectProgram.program S Id Id
}.
Arguments construct {S A Id} _.
Arguments prepare {S A Id} _.
Arguments resume {S A Id} _.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Local Notation no := (λ _,None).

  Definition public : profile S A Id Id := {|
    build := λ d,related (construct c d);
    initialize := λ a,related (prepare c a);
    dispatch := λ a,related (resume c a)
  |}.

  Definition counted : profile (world S Id) A Id Id := {|
    build := observe Some (construct c) no;
    initialize := observe no (prepare c) no;
    dispatch := observe Some (resume c) no
  |}.

  Lemma linked : links public counted.
  Proof.
    constructor.
    - exact (track_answer Some (construct c)).
    - exact (track_answer no (prepare c)).
    - exact (track_answer Some (resume c)).
  Qed.

  Variable release : Id -> option Id -> S -> S.

  Definition activate r fn := EffectProgram.bind (prepare c (setup_for r fn)) (resume c).
  Definition run r := run_scoped (construct c (constructor r)) (activate r) release.

  Theorem run_ok r :
    implements (call public (EffectProgram.released release) r) (run r).
  Proof.
    apply scoped_ok; first apply related_ok. intros fn.
    apply bind_ok; [apply related_ok|intros;apply related_ok].
  Qed.

  Lemma prepare_error r s fn u e t :
    construct c (constructor r) s = (Returned fn,u) ->
    prepare c (setup_for r fn) u = (Raised e,t) ->
    run r s = (Raised e,release fn (Some e) t).
  Proof.
    intros Hfn Ha. by rewrite /run /run_scoped /EffectProgram.bind Hfn
      /cleanup_with /activate /EffectProgram.bind Ha.
  Qed.

  Lemma dispatched r s fn u a v out t :
    construct c (constructor r) s = (Returned fn,u) ->
    prepare c (setup_for r fn) u = (Returned a,v) ->
    resume c a v = (out,t) ->
    run r s = (out,release fn (pending out) t).
  Proof.
    intros Hfn Ha Hr. by rewrite /run /run_scoped /EffectProgram.bind Hfn
      /cleanup_with /activate /EffectProgram.bind Ha Hr.
  Qed.

  (* The ordinary API restricts this same interpreter to empty arguments.
     A successful invocation gets the same activation and release path. *)
  Variable names : EvalBuiltins.callbacks S Id.

  Definition ordinary : EvalProgram.callbacks S A Id := {|
    EvalProgram.names := names;
    EvalProgram.build := construct c;
    EvalProgram.prepare := λ p,prepare c (p.1,p.2,arguments Evaluation.empty,None);
    EvalProgram.dispatch := resume c;
    EvalProgram.release := release
  |}.

  Lemma ordinary_public :
    EvalProgram.public ordinary = EvalInvocation.ordinary public
      (EffectProgram.released release) (λ g,related (EvalBuiltins.run names g)).
  Proof. reflexivity. Qed.

  Lemma ordinary_counted :
    EvalProgram.counted ordinary = EvalInvocation.ordinary counted
      (EffectProgram.released (RegisteredDrop.counted Some release))
      (observe no (EvalBuiltins.run names) no).
  Proof. reflexivity. Qed.

  Lemma ordinary_run env s :
    EvalProgram.run ordinary env s =
    EffectProgram.bind (EvalBuiltins.run names (global_dict env))
      (λ b,run (simple env b)) s.
  Proof.
    rewrite /EvalProgram.run /run_scoped /EvalProgram.make /EvalProgram.find
      /EffectProgram.bind. cbn [ordinary EvalProgram.names].
    by destruct (EvalBuiltins.run names (global_dict env) s) as [[b|e] t].
  Qed.
End Program.
