From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionMachine
  ExpressionLower OperandSort ExpressionSort.

(* A single source-level query for scope, table bounds and result sort.
   It also works for intermediate environments containing scalar locals. *)
Section Static.
  Context `{EqDecision Name}.
  Variable nc nn : nat.
  Variable env : list (Name * operand_sort).
  Local Notation emit := (emit_expression (Layout env.*1 nc nn)).
  Local Notation infer := (expression_sort env).

  Definition static_eval e := emit e ≫= λ _, infer e.
  Definition static_each args := emit_each emit args ≫= λ _, sort_each infer args.
  Definition static_call f args :=
    sort_result (InvokeObject (length args)) (f::args) RefSort.

  Lemma static_local name : static_eval (Expr.Local name) = fetch name env.
  Proof.
    unfold static_eval. cbn [emit_expression local_names expression_sort].
    induction env as [|[y v] vars IH]; first done.
    cbn [fmap list_fmap map resolve fetch fst]. case_decide; first done.
    destruct (resolve name vars.*1); last done. done.
  Qed.

  Lemma static_cons x xs :
    static_each (x::xs) =
      static_eval x ≫= λ v, static_each xs ≫= λ vs, Some (v::vs).
  Proof.
    unfold static_each, static_eval. cbn [emit_each sort_each].
    destruct (emit x), (emit_each emit xs), (infer x); done.
  Qed.

  Lemma static_attribute x k :
    static_eval (Expr.GetAttr x k) =
      static_eval x ≫= λ a, static_eval k ≫= λ b,
        sort_result LookupAttribute [a;b] RefSort.
  Proof.
    unfold static_eval. cbn [emit_expression expression_sort].
    destruct (emit x), (emit k), (infer x); done.
  Qed.

  Lemma static_invoke f args :
    static_eval (Expr.Call f args) =
      static_eval f ≫= λ fv, static_each args ≫= static_call fv.
  Proof.
    unfold static_eval, static_each. cbn [emit_expression expression_sort].
    destruct (emit f), (emit_each emit args), (infer f); try done.
    destruct (sort_each infer args) as [ss|] eqn:H; last done.
    cbn [mbind option_bind]. unfold static_call. by rewrite (sort_each_length _ _ _ H).
  Qed.

  Lemma static_measure x :
    static_eval (Expr.RawLength x) =
      static_eval x ≫= λ v, sort_result MeasureLength [v] ScalarSort.
  Proof. unfold static_eval. cbn [emit_expression expression_sort]. by destruct (emit x). Qed.

  Lemma static_box x :
    static_eval (Expr.BoxInteger x) =
      static_eval x ≫= λ v, sort_result MakeInteger [v] RefSort.
  Proof. unfold static_eval. cbn [emit_expression expression_sort]. by destruct (emit x). Qed.

  Lemma static_checked e :
    static_eval e = emit e ≫= check_result (typed_layout env nc nn).
  Proof.
    unfold static_eval. destruct (emit e) as [code|] eqn:H; last done.
    cbn [mbind option_bind]. unfold check_result.
    rewrite (compiled_expression _ _ _ _ _ H).
    by destruct (infer e).
  Qed.
End Static.
