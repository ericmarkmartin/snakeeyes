From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Evaluation
  Ledger CacheLedger ScopedCall QuietEffect EvalInvocation ExtendedVector
  ExtendedVectorLedger ExtendedStages.

Section Accounting.
  Context {S A : Type} `{Countable Id}.
  Variable p : profile S A Id Id.
  Variable q : profile (S * gmultiset Id) A Id Id.
  Local Notation give := (issued_roots Some).
  Local Notation maybe := (issued_roots id).
  Local Notation borrowed := (issued_roots (λ _,None)).

  Record links := {
    default_tuple : ∀ ds,tracks ∅ give (make_tuple p ds) (make_tuple q ds);
    builtins : ∀ g,tracks ∅ borrowed (locate p g) (locate q g);
    vector : ExtendedVectorLedger.links (vectors p) (vectors q);
    invocation : EvalInvocation.links (functions p) (functions q)
  }.

  Variable Hlink : links.

  Lemma track_invoke a names :
    tracks ∅ give (call p a names) (call q a names).
  Proof.
    apply EvalInvocation.track_call; first apply (invocation Hlink).
    apply (drop _ _ (vector Hlink)).
  Qed.

  Lemma track_branch a : tracks ∅ maybe (branch p a) (branch q a).
  Proof.
    rewrite /branch. destruct (vector_keywords (vector_for a)).
    - apply track_optional,track_invoke.
    - apply ExtendedVectorLedger.track_evaluate; first apply (vector Hlink).
      intros names. apply track_invoke.
  Qed.

  (* The defaults and names tuples, the prepared activation and the
     temporary function have gone away. Only the returned object adds
     an ordinary occurrence, even if its identity aliases a temporary. *)
  Theorem track_evaluate x : tracks ∅ maybe (evaluate p x) (evaluate q x).
  Proof.
    apply (track_scoped_call id).
    - apply (drop _ _ (vector Hlink)).
    - apply (default_tuple Hlink).
    - intros defs. apply (track_chain _ borrowed); [apply (builtins Hlink)| |done].
      intros b. apply track_branch.
  Qed.
End Accounting.
