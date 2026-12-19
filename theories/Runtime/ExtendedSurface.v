From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectRefinement
  Evaluation FrameScopes EvaluatorFields EvalBuiltins EvalStages EvalProgram
  ExtendedVector ExtendedStages ExtendedRefinement ExtendedProgram.

(* One code evaluator for both public APIs. The caller supplies the
   frame environment and code/mapping/closure facts. Resuming existing
   frames is a separate operation outside this profile. *)
Section Model.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable sc : scopes S A Id Id.
  Variable shape_of : S -> Id -> option shape.
  Variable dictionary mapping : S -> Id -> Prop.
  Variable cells : S -> Id -> nat -> Prop.
  Local Notation names := (ExtendedProgram.names c).
  Local Notation p := (ExtendedProgram.public c).
  Local Notation v := (vectors p).
  Local Notation f := (functions p).

  Definition model : evaluator S A Id Id := {|
    frames := with_services sc (λ s _,fallback names s) (ExtendedVector.release v);
    code_shape := shape_of;
    Evaluation.dictionary := dictionary;
    Evaluation.mapping := mapping;
    Evaluation.cells := cells;
    find_builtins := λ g,related (lookup names g);
    module_dict := EvalBuiltins.dictionary names;
    make_defaults := make_tuple p;
    make_names := ExtendedVector.create v;
    reserve_vector := reserve v;
    Evaluation.populate := ExtendedVector.populate v;
    free_vector := free v;
    Evaluation.construct := EvalInvocation.build f;
    Evaluation.prepare := λ fn ns args keys,EvalInvocation.initialize f (fn,ns,args,keys);
    Evaluation.dispatch := λ a flag err s out t,
      flag = 0%Z ∧ err = None ∧ EvalInvocation.dispatch f a s out t;
    Evaluation.activation := λ _ _,None;
    executable := λ _ _ _ _,False
  |}.
  Local Notation q := (ExtendedStages.project model).

  Lemma lookup_exact g s out t :
    resolve model g s out t ↔ related (ExtendedProgram.find c g) s out t.
  Proof. exact (EvalBuiltins.run_ok names g s out t). Qed.

  Lemma forward : compatible p q.
  Proof.
    constructor; try (intros; apply refines_same).
    - intros g s out t. apply lookup_exact.
    - intros [[[fn ns] args] keys]. apply refines_same.
    - intros a s out t Hr. split; first done. by split.
    - by intros name err s t.
    - by intros n err s t.
  Qed.

  Lemma backward : compatible q p.
  Proof.
    constructor; try (intros; apply refines_same).
    - intros g s out t. apply lookup_exact.
    - intros [[[fn ns] args] keys]. apply refines_same.
    - by intros a s out t [_ [_ Hr]].
    - by intros name err s t.
    - by intros n err s t.
  Qed.

  Theorem exact env params s out t :
    eval_extended model env params s out t ↔ evaluate p (env,params) s out t.
  Proof.
    rewrite -(ExtendedStages.agrees model). split;
      [apply (refine q p backward _)|apply (refine p q forward _)].
  Qed.

  Theorem run_ok env params :
    implements (eval_extended model env params) (ExtendedProgram.run c (env,params)).
  Proof. intros s out t. rewrite exact. apply ExtendedProgram.run_ok. Qed.

  Local Notation ordinary := (ExtendedProgram.ordinary c).

  Theorem ordinary_exact env s out t :
    eval_code model env s out t ↔ EvalStages.evaluate (EvalProgram.public ordinary) env s out t.
  Proof.
    rewrite -(EvalStages.exact model). split.
    - apply (EvalStages.refine _ _ env (ordinary_ok q p backward)).
    - apply (EvalStages.refine _ _ env (ordinary_ok p q forward)).
  Qed.

  Theorem ordinary_run_ok env : implements (eval_code model env) (EvalProgram.run ordinary env).
  Proof. intros s out t. rewrite ordinary_exact. apply EvalProgram.run_ok. Qed.
End Model.
