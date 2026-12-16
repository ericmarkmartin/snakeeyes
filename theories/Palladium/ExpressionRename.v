From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval.

(* Only local variables live in the source namespace. Pool indices,
   dynamic name lookup and the order of effects are unchanged. *)
Fixpoint rename_locals {X Y} (rename : X -> Y) (e : Expr.expression X) : Expr.expression Y :=
  match e with
  | Expr.Local x => Expr.Local (rename x)
  | Expr.Constant i => Expr.Constant i
  | Expr.NameLiteral i => Expr.NameLiteral i
  | Expr.Global i => Expr.Global i
  | Expr.GetAttr x name => Expr.GetAttr (rename_locals rename x) (rename_locals rename name)
  | Expr.Call f args => Expr.Call (rename_locals rename f) (rename_locals rename <$> args)
  | Expr.Scalar z => Expr.Scalar z
  | Expr.RawLength x => Expr.RawLength (rename_locals rename x)
  | Expr.BoxInteger x => Expr.BoxInteger (rename_locals rename x)
  end.

Definition evaluations_agree {W Id A} (run other : evaluation W Id A) :=
  ∀ w k fail, run w k fail <-> other w k fail.

Lemma followed_agrees {W Id A B} (p q : evaluation W Id A) (f g : A -> evaluation W Id B) :
  continues q -> evaluations_agree p q ->
  (∀ x, evaluations_agree (f x) (g x)) ->
  evaluations_agree (followed p f) (followed q g).
Proof.
  intros Hq Hpq Hfg w k fail. unfold followed. rewrite Hpq. apply Hq. intros v t. apply Hfg.
Qed.

Lemma arguments_agree {W Id A X Y} (rename : X -> Y)
    (p : Y -> evaluation W Id A) (q : X -> evaluation W Id A) args :
  (∀ x, continues (q x)) ->
  Forall (λ x, evaluations_agree (p (rename x)) (q x)) args ->
  evaluations_agree (evaluate_all p (rename <$> args)) (evaluate_all q args).
Proof.
  intros Hq. induction 1 as [|x xs Hx _ IH]; first done.
  cbn [fmap list_fmap map evaluate_all].
  apply followed_agrees; [apply Hq|done|]. intros v.
  apply followed_agrees; [apply all_continue, Forall_forall; done|done|done].
Qed.

Theorem evaluate_renamed `{EqDecision X, EqDecision Y} {W Id : Type}
    (api : expression_runtime W Id) table mode (rename : X -> Y) original target e :
  (∀ x, fetch (rename x) target = fetch x original) ->
  evaluations_agree (evaluate api table target mode (rename_locals rename e))
    (evaluate api table original mode e).
Proof.
  intros Henv. induction e using Expr.expression_induction; cbn [rename_locals evaluate].
  - by rewrite Henv.
  - done.
  - done.
  - done.
  - apply followed_agrees; [apply evaluate_continues|done|]. intros x'.
    apply followed_agrees; [apply evaluate_continues|done|done].
  - apply followed_agrees; [apply evaluate_continues|done|]. intros f'.
    apply followed_agrees; last done.
    + apply all_continue, Forall_forall. intros. apply evaluate_continues.
    + apply arguments_agree; [apply evaluate_continues|done].
  - done.
  - apply followed_agrees; [apply evaluate_continues|done|done].
  - apply followed_agrees; [apply evaluate_continues|done|done].
Qed.
