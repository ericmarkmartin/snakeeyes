From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ScopedCall Evaluation
  Ledger CacheLedger CacheProgram RunLedger CompilerStages CompilerProgram
  EvalStages EvalProgram ExpressionRun ExpressionStages.

Section Execution.
  Context {S A T : Type} `{Countable Id}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : EvalProgram.callbacks S A Id.
  Local Notation project := (λ co g,EvalProgram.run e (Env co g None)).
  Local Notation release := (EvalProgram.release e).
  Definition public := assemble (CompilerProgram.public c) (EvalProgram.public e).
  Definition counted := assemble (CompilerProgram.counted c) (EvalProgram.counted e).

  Definition run a g := run_scoped (CompilerProgram.run c a) (λ co,project co g) release.

  Theorem run_ok a g : implements (execute public a g) (run a g).
  Proof.
    apply scoped_ok.
    - exact (CompilerProgram.run_ok c a).
    - intros co. exact (EvalProgram.run_ok e (Env co g None)).
  Qed.

  Lemma linked a g :
    tracks ∅ (issued_roots Some) (execute public a g) (execute counted a g).
  Proof.
    exact (track _ _ _ _ a g (CompilerProgram.linked c) (EvalProgram.linked e)).
  Qed.

  Theorem exact_counted a g s rs out t :
    run a g s = (out,t) ->
    ∀ r after,execute counted a g (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof. exact (exact_run None Some _ _ _ (linked a g) (run_ok a g) s rs out t). Qed.

  Lemma compile_error a g s err t :
    CompilerProgram.run c a s = (Raised err,t) -> run a g s = (Raised err,t).
  Proof. intros Hok. by rewrite /run /run_scoped /EffectProgram.bind Hok. Qed.

  Lemma compiled a g s co u out t :
    CompilerProgram.run c a s = (Returned co,u) -> project co g u = (out,t) ->
    run a g s = (out,release co (pending out) t).
  Proof.
    intros Hc He. by rewrite /run /run_scoped /EffectProgram.bind Hc /cleanup_with He.
  Qed.

  (* Callback changes before the evaluator are reflected in u. The
     counted guard can also inspect the newly issued code occurrence. *)
  Theorem ready_counted valid a g s rs :
    ready counted valid a g (s,rs) ↔ ∀ co u,
      CompilerProgram.run c a s = (Returned co,u) -> valid (u,rs ⊎ {[+ co +]}) (co,g).
  Proof.
    destruct (CompilerProgram.run c a s) as [out t] eqn:Hr.
    have Hmake := CompilerProgram.exact_counted c a s rs out t Hr. split.
    - intros Hok co u [= -> ->]. apply Hok. by apply Hmake.
    - intros Hok co u Hco. apply Hmake in Hco as [<- ->]. by apply Hok.
  Qed.

  Lemma ready_public valid a g s :
    ready public valid a g s ↔ ∀ co u,
      CompilerProgram.run c a s = (Returned co,u) -> valid u (co,g).
  Proof.
    split.
    - intros Hok co u Hc. apply Hok, (proj2 (CompilerProgram.run_ok c a s _ _)).
      by rewrite Hc.
    - intros Hok co u Hc. apply Hok. apply (CompilerProgram.run_ok c a s) in Hc as [-> ->].
      by apply surjective_pairing.
  Qed.
End Execution.
