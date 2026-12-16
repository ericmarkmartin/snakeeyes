From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval.

(* Extend strict expressions without changing their semantics. IfElse
   branches on an object and Guard also retains that operand on the
   short path. Guard true is "and", Guard false is "or". *)
Module Conditional.
  Inductive term (Name : Type) :=
    | Strict (expression : Expr.expression Name)
    | IfElse (test yes no : term Name)
    | Guard (second_on_true : bool) (left right : term Name)
    | GetAttr (receiver name : term Name)
    | Call (callee : term Name) (arguments : list (term Name))
    | RawLength (object : term Name)
    | BoxInteger (scalar : term Name).
  Arguments Strict {Name} _.
  Arguments IfElse {Name} _ _ _.
  Arguments Guard {Name} _ _ _.
  Arguments GetAttr {Name} _ _.
  Arguments Call {Name} _ _.
  Arguments RawLength {Name} _.
  Arguments BoxInteger {Name} _.

  Definition And {Name} := @Guard Name true.
  Definition Or {Name} := @Guard Name false.

  Lemma term_induction {Name} (P : term Name -> Prop) :
    (∀ e, P (Strict e)) ->
    (∀ t x y, P t -> P x -> P y -> P (IfElse t x y)) ->
    (∀ b x y, P x -> P y -> P (Guard b x y)) ->
    (∀ x key, P x -> P key -> P (GetAttr x key)) ->
    (∀ f args, P f -> Forall P args -> P (Call f args)) ->
    (∀ x, P x -> P (RawLength x)) ->
    (∀ x, P x -> P (BoxInteger x)) ->
    ∀ e, P e.
  Proof.
    intros Hs Hif Hg Hattr Hcall Hlen Hbox.
    fix IH 1. intros [e|t x y|b x y|x key|f args|x|x].
    - apply Hs.
    - apply Hif; apply IH.
    - apply Hg; apply IH.
    - apply Hattr; apply IH.
    - apply Hcall; first apply IH.
      induction args as [|x xs Hxs]; constructor; [apply IH|apply Hxs].
    - apply Hlen, IH.
    - apply Hbox, IH.
  Qed.
End Conditional.

Definition operand_truth {W Id} (truth : Id -> effect W bool Id) (value : datum Id) :=
  match value with
  | ObjectValue x => truth x
  | ScalarValue _ => impossible_effect
  end.

Section Source.
  Import Conditional.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable truth : Id -> effect W bool Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable mode : observation.
  Local Notation observe := (observe_effect mode (W:=W) (Id:=Id) (A:=datum Id)).
  Local Notation test v := (observe_effect mode (operand_truth truth v)).

  Fixpoint evaluate_term (e : term Name) : evaluation W Id (datum Id) :=
    match e with
    | Strict x => evaluate api table locals mode x
    | IfElse t x y => followed (evaluate_term t) (λ v,
        followed (test v) (λ b, if b then evaluate_term x else evaluate_term y))
    | Guard take x y => followed (evaluate_term x) (λ v, followed (test v) (λ b,
        if Bool.eqb take b then evaluate_term y else λ w k _, k v w))
    | GetAttr x key => followed (evaluate_term x) (λ v,
        followed (evaluate_term key) (λ k, observe (attribute_effect api v k)))
    | Call f args => followed (evaluate_term f) (λ v, followed (evaluate_all evaluate_term args)
        (λ vs, observe (call_effect api v vs)))
    | RawLength x => followed (evaluate_term x) (λ v, observe (measure_effect api v))
    | BoxInteger x => followed (evaluate_term x) (λ v, observe (wrap_effect api v))
    end.

  Definition return_term e w (post : expression_result Id -> W -> Prop) :=
    evaluate_term e w (λ v, post (Returned v)) (λ err, post (Raised err)).

  Lemma term_continues e : continues (evaluate_term e).
  Proof.
    induction e using term_induction; cbn [evaluate_term].
    - apply evaluate_continues.
    - apply followed_continues; first done. intros v.
      apply followed_continues; first apply observe_continues. by intros [].
    - apply followed_continues; first done. intros v.
      apply followed_continues; first apply observe_continues.
      intros flag. destruct (Bool.eqb b flag); first done.
      intros w k k' fail Hk. apply Hk.
    - apply followed_continues; first done. intros v.
      apply followed_continues; first done. intros key'. apply observe_continues.
    - apply followed_continues; first done. intros v.
      apply followed_continues; first by apply all_continue.
      intros vs. apply observe_continues.
    - apply followed_continues; first done. intros v. apply observe_continues.
    - apply followed_continues; first done. intros v. apply observe_continues.
  Qed.
End Source.
