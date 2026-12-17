From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement FrameScopes Evaluation
  Compilation Ledger CacheLedger CompilerStages CompilerLedger EvalStages ExpressionRun.

(* The selected compiler uses Py_eval_input. Once evaluation returns,
   its release service drops the code reference on both exits. A path
   decoder can use a different release service inside compilation. *)
Section Execution.
  Context {W A O E T : Type}.
  Variable c : CompilerStages.profile W O E T.
  Variable e : EvalStages.profile W A O E.

  Definition assemble : ExpressionRun.profile W O E := {|
    make := CompilerStages.compile c;
    ExpressionRun.evaluate := λ x,EvalStages.evaluate e (ExpressionRun.defaults x);
    release_code := EvalStages.drop e
  |}.

End Execution.

Section Refinement.
  Context {W A O E T : Type}.
  Variable c : CompilerStages.profile W O E T.
  Variable e : EvalStages.profile W A O E.

  Theorem refine c' e' :
    CompilerStages.compatible c c' -> EvalStages.compatible e e' ->
    ExpressionRun.compatible (assemble c e) (assemble c' e').
  Proof.
    intros Hc He. constructor.
    - exact (CompilerStages.refine c c' Hc).
    - intros x. exact (EvalStages.refine e e' (ExpressionRun.defaults x) He).
    - exact (EvalStages.release_ok e e' He).
  Qed.

  Variable m : compiler W A O E T.
  Local Notation em := (evaluator_model m).
  Local Notation cm := (CompilerStages.project m Expression).
  Local Notation ev := (EvalStages.project em).
  Local Notation public := (ExpressionRun.project m).

  Theorem specialize :
    CompilerStages.compatible c cm -> CompilerStages.fields c (certificate m) ->
    EvalStages.compatible e ev -> ExpressionRun.compatible (assemble c e) public.
  Proof.
    intros Hc Hfields He. constructor.
    - intros a. exact (CompilerStages.specialize m Expression c a Hc Hfields).
    - intros x w out t H. apply EvalStages.exact.
      exact (EvalStages.refine e ev (ExpressionRun.defaults x) He w out t H).
    - exact (EvalStages.release_ok e ev He).
  Qed.

  (* Global and local dictionary evidence is only required after a
     successful compiler call, including its final path release. *)
  Lemma ready_from_public a g w :
    ExpressionRun.compatible (assemble c e) public ->
    globals_ready m a.1 a.2 g w ->
    ready (assemble c e) (valid_defaults em) a g w.
  Proof.
    intros H Hready co t Hmake.
    apply (proj2 (ready_exact m _ _ _ _) Hready co t).
    exact (make_ok _ _ H a w (Returned co) t Hmake).
  Qed.
End Refinement.

Lemma projection {W A O E T} (m : compiler W A O E T) :
  ExpressionRun.compatible (ExpressionRun.project m)
    (assemble (CompilerStages.project m Expression) (EvalStages.project (evaluator_model m))).
Proof.
  constructor.
  - exact (CompilerStages.projection m Expression).
  - intros x w out t H. by apply EvalStages.exact.
  - by intros x err w t.
Qed.

Section Ledger.
  Context {S A T : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Variable c : CompilerStages.profile S Id Id T.
  Variable c' : CompilerStages.profile W Id Id T.
  Variable e : EvalStages.profile S A Id Id.
  Variable e' : EvalStages.profile W A Id Id.

  Theorem track a g :
    CompilerLedger.links c c' -> EvalStages.links e e' ->
    tracks ∅ (issued_roots Some) (execute (assemble c e) a g) (execute (assemble c' e') a g).
  Proof.
    intros Hc He. apply track_execution.
    - exact (track_compile c c' Hc a).
    - intros co. exact (track_evaluate e e' (Env co g None) He).
    - exact (dispose e e' He).
  Qed.
End Ledger.
