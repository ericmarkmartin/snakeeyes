From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionFrame ExpressionExact Block.

(* Specialize leading object parameters to existing constant slots.
   This does not resolve a global name, or infer that a mutable
   binding will still refer to this identity at invocation time. *)
Section Argument.
  Context `{EqDecision Name} {Id : Type}.
  Local Notation source := (local_block Name Id).

  Definition close_argument (b : source) i :=
    let body := returning b in
    match formals body, constants (body_pool body) !! i with
    | x :: rest, Some v =>
        if bool_decide (x ∉ rest) then
          Some (v,Block ((x,Expr.Constant i) :: initializers b)
            (Body (code_identity body) rest (body_pool body) (body_statement body)))
        else None
    | _, _ => None
    end.

  (* The check on x prevents closing over one of two duplicate
     formals from making previously rejected code pass lowering. *)
  Inductive closes : source -> nat -> Id -> source -> Prop :=
    | ClosesArgument bs code x rest table stmt i v :
        constants table !! i = Some v -> x ∉ rest ->
        closes (Block bs (Body code (x :: rest) table stmt)) i v
          (Block ((x,Expr.Constant i) :: bs) (Body code rest table stmt)).

  Lemma close_argument_iff b i v closed :
    close_argument b i = Some (v,closed) <-> closes b i v closed.
  Proof.
    split.
    - destruct b as [bs [code [|x rest] table stmt]]; first done.
      cbn [close_argument returning formals body_pool].
      destruct (constants table !! i) as [value|] eqn:Hi; last done.
      case_bool_decide; last done. intros [= <- <-]. by constructor.
    - destruct 1 as [bs code x rest table stmt i v Hi Hfresh]. cbn [close_argument returning formals body_pool].
      by rewrite Hi bool_decide_true.
  Qed.

  Lemma close_pool b i v closed :
    closes b i v closed ->
    body_pool (returning closed) = body_pool (returning b) ∧
    body_roots (returning closed) = body_roots (returning b) ∧
    constants (body_pool (returning b)) !! i = Some v.
  Proof. by destruct 1. Qed.

  Lemma close_source {W} (api : expression_runtime W Id)
      mode b i v closed xs w post :
    closes b i v closed ->
    (evaluate_block api mode closed xs w post <->
     evaluate_block api mode b (v :: xs) w post).
  Proof.
    destruct 1 as [bs code x rest table stmt j y Hy _].
    cbn [evaluate_block returning body_pool body_statement initializers evaluate_bindings].
    rewrite (exact_constant _ _ _ _ _ _ Hy).
    done.
  Qed.

  Lemma close_emit b i v closed n :
    closes b i v closed ->
    emit_block closed n =
      (SaveCode [LoadConstant i]) <$> emit_block b (S n).
  Proof.
    destruct 1 as [bs code x rest table stmt j y Hy Hfresh].
    have Hj : Nat.ltb j (length (constants table)) = true.
    { apply Nat.ltb_lt. by apply lookup_lt_Some in Hy. }
    unfold emit_block. cbn [returning formals length]. case_bool_decide as Hrest; case_bool_decide as Hparams.
    - cbn [initializers body_statement body_layout body_pool emit_bindings
        emit_expression constant_count]. by rewrite Hj.
    - exfalso. rewrite NoDup_cons in Hparams. naive_solver lia.
    - exfalso. rewrite NoDup_cons in Hparams. naive_solver lia.
    - done.
  Qed.
End Argument.
