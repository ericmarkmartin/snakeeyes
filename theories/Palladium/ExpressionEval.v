From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Named Expression.

(* The same source semantics answers two questions. Can the expression
   produce a particular observation? Does it always make progress and
   satisfy a postcondition, even with nondeterministic callbacks? *)
Inductive observation := Possible | Required.
Definition evaluation W Id A :=
  W -> (A -> W -> Prop) -> (Id -> W -> Prop) -> Prop.

Section Semantics.
  Context {W Id A B : Type}.
  Implicit Types (op : effect W A Id) (mode : observation)
    (k : A -> W -> Prop) (fail : Id -> W -> Prop).

  Definition dispatch_exit k fail (out : api_result A Id) :=
    match out with Returned v => k v | Raised e => fail e end.

  Definition observe_effect mode op : evaluation W Id A :=
    λ w k fail,
      match mode with
      | Possible => ∃ out after, op w out after ∧ dispatch_exit k fail out after
      | Required => (∃ out after, op w out after) ∧
          ∀ out after, op w out after -> dispatch_exit k fail out after
      end.

  Definition followed (first : evaluation W Id A) (next : A -> evaluation W Id B)
      : evaluation W Id B :=
    λ w post fail, first w (λ v mid, next v mid post fail) fail.

  Definition continues (run : evaluation W Id A) :=
    ∀ w k k' fail, (∀ v after, k v after <-> k' v after) ->
      (run w k fail <-> run w k' fail).

  Lemma observe_continues mode op : continues (observe_effect mode op).
  Proof.
    intros w k k' fail H. have Heq (out : api_result A Id) after :
      dispatch_exit k fail out after <-> dispatch_exit k' fail out after
        by destruct out; [apply H|done].
    destruct mode; split.
    - intros (r & after & Hrun & Hpost). exists r, after. split; first done. by apply Heq.
    - intros (r & after & Hrun & Hpost). exists r, after. split; first done. by apply Heq.
    - intros [Hen Hpost]. split; first done. intros r after Ha. by apply Heq, Hpost.
    - intros [Hen Hpost]. split; first done. intros r after Ha. by apply Heq, Hpost.
  Qed.

  Lemma observe_at mode op w r after k fail :
    (∀ out next, op w out next <-> out = r ∧ next = after) ->
    (observe_effect mode op w k fail <-> dispatch_exit k fail r after).
  Proof.
    intros H. destruct mode.
    - split.
      + intros (out & next & Hrun & Hpost). by apply H in Hrun as [-> ->].
      + intros Hpost. exists r, after. split; last done. by apply H.
    - split.
      + intros [_ Hpost]. apply Hpost. by apply H.
      + intros Hpost. split.
        * exists r, after. by apply H.
        * intros out next Hrun. by apply H in Hrun as [-> ->].
  Qed.

  Lemma observe_success mode (v : A) w k fail :
    observe_effect mode (succeed v) w k fail <-> k v w.
  Proof. by apply (observe_at mode _ _ (Returned v) w). Qed.
End Semantics.

Lemma followed_continues {W Id A B} (first : evaluation W Id A) (next : A -> evaluation W Id B) :
    continues first -> (∀ x, continues (next x)) -> continues (followed first next).
  Proof.
    intros Hfirst Hnext w k k' fail H. apply Hfirst.
    intros v after. by apply Hnext.
  Qed.



(* Function and argument expressions are sequenced explicitly. No
   argument is evaluated after an exception in an earlier expression. *)
Section List.
  Context {W Id A V : Type}.
  Variable run : A -> evaluation W Id V.
  Fixpoint evaluate_all (xs : list A) : evaluation W Id (list V) :=
    match xs with
    | [] => λ w k _, k [] w
    | e :: rest => followed (run e) (λ v, followed (evaluate_all rest)
        (λ values w k _, k (v :: values) w))
    end.

  Lemma all_continue xs :
    Forall (λ x, continues (run x)) xs -> continues (evaluate_all xs).
  Proof.
    induction 1 as [|a xs Hx _ IH].
    - intros w k k' fail H. apply H.
    - apply followed_continues; first done. intros v.
      apply followed_continues; first done. intros vs w k k' fail H. apply H.
  Qed.
End List.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable mode : observation.
  Local Notation observe := (observe_effect mode (W := W) (Id := Id) (A := datum Id)).
  Local Notation literal n :=
    (observe (option_effect (ObjectValue <$> name_ids (name_literals table) !! n))).

  (* This interpreter uses the source local names directly. It knows
     nothing about temporary stacks, offsets or generated instructions. *)
  Fixpoint evaluate (e : Expr.expression Name) : evaluation W Id (datum Id) :=
    match e with
    | Expr.Local name => observe (option_effect (fetch name locals))
    | Expr.Constant i => observe (option_effect (ObjectValue <$> constants table !! i))
    | Expr.NameLiteral i => literal i
    | Expr.Global i => followed (literal i) (λ key, observe (global_effect api key))
    | Expr.GetAttr receiver name => followed (evaluate receiver) (λ x,
        followed (evaluate name) (λ key, observe (attribute_effect api x key)))
    | Expr.Call callee args => followed (evaluate callee) (λ f,
        followed (evaluate_all evaluate args) (λ vs, observe (call_effect api f vs)))
    | Expr.Scalar z => observe (succeed (ScalarValue z))
    | Expr.RawLength object => followed (evaluate object) (λ x, observe (measure_effect api x))
    | Expr.BoxInteger scalar => followed (evaluate scalar) (λ v, observe (wrap_effect api v))
    end.

  Definition evaluate_return (s : Expr.statement Name) w (post : expression_result Id -> W -> Prop) :=
    match s with
    | Expr.Return e => evaluate e w (λ v, post (Returned v)) (λ e, post (Raised e))
    end.

  Lemma evaluate_continues e : continues (evaluate e).
  Proof.
    induction e using Expr.expression_induction; cbn [evaluate];
      repeat first [assumption | apply observe_continues | apply all_continue; assumption |
        apply followed_continues | intro].
  Qed.
End Source.
