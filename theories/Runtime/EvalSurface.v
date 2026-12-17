From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram FrameScopes Evaluation
  EvaluatorFields EvalBuiltins EvalStages EvalProgram.

(* A partial evaluator for PyEval_EvalCode. Other frame operations
   belong to the surrounding interpreter. Extended argument binding
   and transfers to existing frames lie outside this profile. *)
Section Surface.
  Context {S A : Type} `{Countable Id}.
  Variable c : EvalProgram.callbacks S A Id.
  Variable sc : scopes S A Id Id.
  Variable shape_of : S -> Id -> option shape.
  Variable dictionary mapping : S -> Id -> Prop.
  Local Notation names := (EvalProgram.names c).
  Local Notation absent := (λ _ _ _,False).

  Definition model : evaluator S A Id Id := {|
    frames := with_services sc (λ s _,fallback names s) (released (EvalProgram.release c));
    code_shape := shape_of;
    Evaluation.dictionary := dictionary;
    Evaluation.mapping := mapping;
    cells := absent;
    find_builtins := λ g,related (lookup names g);
    module_dict := EvalBuiltins.dictionary names;
    make_defaults := λ _,absent;
    make_names := λ _,absent;
    reserve_vector := λ _,absent;
    populate := λ _ _,absent;
    free_vector := absent;
    Evaluation.construct := λ d,related (build c d);
    Evaluation.prepare := λ fn ns args keys s out t,
      args = arguments Evaluation.empty ∧ keys = None ∧
      related (EvalProgram.prepare c (fn,ns)) s out t;
    Evaluation.dispatch := λ a flag err s out t,
      flag = 0%Z ∧ err = None ∧ related (EvalProgram.dispatch c a) s out t;
    Evaluation.activation := λ _ _,None;
    executable := λ _,absent
  |}.
  Local Notation q := (EvalStages.project model).
  Local Notation p := (EvalProgram.public c).

  Lemma lookup_exact g s out t :
    resolve model g s out t ↔ related (EvalProgram.find c g) s out t.
  Proof. exact (EvalBuiltins.run_ok names g s out t). Qed.

  Lemma forward : compatible p q.
  Proof.
    constructor.
    - intros g s out t. apply lookup_exact.
    - by intros env b s out t.
    - intros env fn s out t Henter. split; first done. by split.
    - intros a s out t Hrun. split; first done. by split.
    - by intros fn err s t.
  Qed.

  Lemma backward : compatible q p.
  Proof.
    constructor.
    - intros g s out t. apply lookup_exact.
    - by intros env b s out t.
    - by intros env fn s out t [_ [_ Henter]].
    - by intros a s out t [_ [_ Hrun]].
    - by intros fn err s t.
  Qed.

  Theorem exact env s out t :
    eval_code model env s out t ↔ evaluate p env s out t.
  Proof.
    rewrite -(EvalStages.exact model). split;
      [apply (refine q p env backward)|apply (refine p q env forward)].
  Qed.

  Theorem run_ok env : implements (eval_code model env) (EvalProgram.run c env).
  Proof.
    intros s out t. rewrite exact. apply EvalProgram.run_ok.
  Qed.
End Surface.
