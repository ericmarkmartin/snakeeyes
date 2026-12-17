From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram FrameScopes Evaluation
  ScopedCall CacheProgram CacheLedger RunLedger RegisteredDrop EvalBuiltins EvalStages.

Record callbacks (S A Id : Type) := {
  names : EvalBuiltins.callbacks S Id;
  build : descriptor Id -> EffectProgram.program S Id Id;
  prepare : Id * Id -> EffectProgram.program S A Id;
  dispatch : A -> EffectProgram.program S Id Id;
  release : Id -> option Id -> S -> S
}.
Arguments names {S A Id} _.
Arguments build {S A Id} _.
Arguments prepare {S A Id} _.
Arguments dispatch {S A Id} _.
Arguments release {S A Id} _.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Local Notation no := (λ _,None).

  Definition find := EvalBuiltins.run (names c).
  Definition construct env b := build c (descriptor_for env b).
  Definition initialize env fn := prepare c (fn,locals env).
  Definition public : profile S A Id Id := {|
    locate := λ g,related (find g);
    create := λ env b,related (construct env b);
    enter := λ env fn,related (initialize env fn);
    resume := λ a,related (dispatch c a);
    drop := EffectProgram.released (release c)
  |}.

  Definition counted : profile (world S Id) A Id Id := {|
    locate := observe no find no;
    create := λ env,observe Some (construct env) no;
    enter := λ env,observe no (initialize env) no;
    resume := observe Some (dispatch c) no;
    drop := EffectProgram.released (RegisteredDrop.counted Some (release c))
  |}.

  Lemma linked : links public counted.
  Proof.
    constructor.
    - exact (track_answer no find).
    - intros env. exact (track_answer Some (construct env)).
    - intros env. exact (track_answer no (initialize env)).
    - exact (track_answer Some (dispatch c)).
    - exact (consume Some (release c)).
  Qed.

  Definition make env := EffectProgram.bind (find (global_dict env)) (construct env).
  Definition invoke env fn := EffectProgram.bind (initialize env fn) (dispatch c).
  Definition run env := run_scoped (make env) (invoke env) (release c).

  Lemma make_ok env : implements (acquire public env) (make env).
  Proof. apply bind_ok; [apply related_ok|intros; apply related_ok]. Qed.

  Lemma invoke_ok env fn : implements (activate public env fn) (invoke env fn).
  Proof. apply bind_ok; [apply related_ok|intros; apply related_ok]. Qed.

  Theorem run_ok env : implements (evaluate public env) (run env).
  Proof. apply scoped_ok; [apply make_ok|apply invoke_ok]. Qed.

  Theorem exact_counted env s rs out t :
    run env s = (out,t) ->
    ∀ r after,evaluate counted env (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof.
    exact (exact_run None Some _ _ _ (track_evaluate public counted env linked)
      (run_ok env) s rs out t).
  Qed.

  Lemma lookup_error env s e t :
    find (global_dict env) s = (Raised e,t) -> run env s = (Raised e,t).
  Proof. by intros Hfind; rewrite /run /run_scoped /make /EffectProgram.bind Hfind. Qed.

  Lemma enter_error env s fn u e t :
    make env s = (Returned fn,u) -> initialize env fn u = (Raised e,t) ->
    run env s = (Raised e,release c fn (Some e) t).
  Proof.
    intros Hfn Hfail. by rewrite /run /run_scoped /EffectProgram.bind Hfn
      /cleanup_with /invoke /EffectProgram.bind Hfail.
  Qed.

  Lemma completed env s fn u a v out t :
    make env s = (Returned fn,u) -> initialize env fn u = (Returned a,v) ->
    dispatch c a v = (out,t) -> run env s = (out,release c fn (pending out) t).
  Proof.
    intros Hfn Henter Hrun. by rewrite /run /run_scoped /EffectProgram.bind Hfn
      /cleanup_with /invoke /EffectProgram.bind Henter Hrun.
  Qed.
End Program.
