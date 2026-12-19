From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram VectorArguments
  Evaluation ScopedCall CacheProgram CacheLedger RunLedger EvalBuiltins
  EvalInvocation InvocationProgram ExtendedVectorProgram ExtendedStages ExtendedLedger.

Record callbacks (S A Id : Type) := {
  defaults_tuple : list Id -> EffectProgram.program S Id Id;
  names : EvalBuiltins.callbacks S Id;
  storage : ExtendedVectorProgram.callbacks S Id;
  code : InvocationProgram.callbacks S A Id
}.
Arguments defaults_tuple {S A Id} _.
Arguments names {S A Id} _.
Arguments storage {S A Id} _.
Arguments code {S A Id} _.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Local Notation no := (λ _,None).
  Local Notation v := (storage c).
  Local Notation drop := (ExtendedVectorProgram.drop v).

  Definition find := EvalBuiltins.run (names c).
  Definition ordinary := InvocationProgram.ordinary (code c) drop (names c).

  Definition public : profile S A Id Id := {|
    make_tuple := λ ds,related (defaults_tuple c ds);
    locate := λ g,related (find g);
    vectors := ExtendedVectorProgram.public v;
    functions := InvocationProgram.public (code c)
  |}.

  Definition counted : profile (world S Id) A Id Id := {|
    make_tuple := observe Some (defaults_tuple c) no;
    locate := observe no find no;
    vectors := ExtendedVectorProgram.counted v;
    functions := InvocationProgram.counted (code c)
  |}.

  Lemma linked : links public counted.
  Proof.
    constructor.
    - exact (track_answer Some (defaults_tuple c)).
    - exact (track_answer no find).
    - apply ExtendedVectorProgram.linked.
    - apply InvocationProgram.linked.
  Qed.

  Definition invoke a keys := InvocationProgram.run (code c) drop (invoke_with a keys).
  Definition named a k := invoke a (Some k).
  Definition branch a :=
    match vector_keywords (vector_for a) with
    | [] => EffectProgram.bind (invoke a None) (λ x,ret (Some x))
    | _ :: _ => ExtendedVectorProgram.run v (vector_for a) (named a)
    end.
  Definition start (x : request Id) := defaults_tuple c (defaults x.2).
  Definition body (x : request Id) defs :=
    EffectProgram.bind (find (global_dict x.1)) (λ b,branch (x,defs,b)).
  Definition run x := run_scoped (start x) (body x) drop.

  Lemma invoke_ok a keys : implements (call public a keys) (invoke a keys).
  Proof. apply InvocationProgram.run_ok. Qed.

  Lemma branch_ok a : implements (ExtendedStages.branch public a) (branch a).
  Proof.
    rewrite /ExtendedStages.branch /branch. destruct (vector_keywords (vector_for a)).
    - apply bind_ok; [apply invoke_ok|intros;apply ret_ok].
    - apply ExtendedVectorProgram.run_ok. intros k. apply invoke_ok.
  Qed.

  Theorem run_ok x : implements (evaluate public x) (run x).
  Proof.
    apply scoped_ok; first apply related_ok. intros defs.
    apply bind_ok; [apply related_ok|intros;apply branch_ok].
  Qed.

  Theorem exact_counted x s rs out t :
    run x s = (out,t) ->
    ∀ r after,evaluate counted x (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued id out)).
  Proof.
    exact (exact_run None id _ _ _ (track_evaluate public counted linked x)
      (run_ok x) s rs out t).
  Qed.

  Lemma defaults_error x s e t :
    start x s = (Raised e,t) -> run x s = (Raised e,t).
  Proof. intros Hfail. by rewrite /run /run_scoped /EffectProgram.bind Hfail. Qed.

  Lemma lookup_error x s defs u e t :
    start x s = (Returned defs,u) -> find (global_dict x.1) u = (Raised e,t) ->
    run x s = (Raised e,drop defs (Some e) t).
  Proof.
    intros Hdef Hfind. by rewrite /run /run_scoped /EffectProgram.bind Hdef
      /cleanup_with /body /EffectProgram.bind Hfind.
  Qed.

  Lemma resolved_call x s defs u b found out t :
    start x s = (Returned defs,u) -> find (global_dict x.1) u = (Returned b,found) ->
    branch (x,defs,b) found = (out,t) ->
    run x s = (out,drop defs (pending out) t).
  Proof.
    intros Hdef Hfind Hrun. by rewrite /run /run_scoped /EffectProgram.bind Hdef
      /cleanup_with /body /EffectProgram.bind Hfind Hrun.
  Qed.

  Lemma silent_failure x s defs u b found keys prepared failed :
    vector_keywords (arguments x.2) ≠ [] ->
    start x s = (Returned defs,u) -> find (global_dict x.1) u = (Returned b,found) ->
    new_tuple v (length (vector_keys (arguments x.2))) found = (Returned keys,prepared) ->
    allocate v (length (vector_values (arguments x.2))) prepared = (false,failed) ->
    run x s = (Returned None,drop defs None (drop keys None failed)).
  Proof.
    intros Hkw Hdef Hfind Hn Hr.
    apply (resolved_call x s defs u b found (Returned None) (drop keys None failed) Hdef Hfind).
    rewrite /branch /vector_for /=. destruct (vector_keywords (arguments x.2)); first done.
    apply (no_storage _ _ _ _ _ _ _ Hn Hr).
  Qed.
End Program.
