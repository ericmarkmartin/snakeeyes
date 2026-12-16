From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionLower OperandSort
  ExpressionSort DescriptorLower.

Lemma join_emits x y :
  is_Some (join_code x y) <-> is_Some x ∧ is_Some y.
Proof.
  destruct x as [a|], y as [b|]; cbn [join_code];
    naive_solver.
Qed.

Section Lower.
  Context `{EqDecision Name}.
  Variable slot : nat.
  Variable scope : layout Name.
  Local Notation lower := (lower_getattr (Name:=Name) slot).
  Local Notation emit := (emit_expression scope).

  Lemma emit_arguments_lowered args :
    Forall (λ e, is_Some (emit (lower e)) <-> is_Some (emit e)) args ->
    is_Some (emit_each emit (lower <$> args)) <-> is_Some (emit_each emit args).
  Proof.
    induction 1 as [|e args He _ IH]; first done.
    rewrite fmap_cons /= !join_emits He IH. done.
  Qed.

  Theorem emit_getattr e :
    slot < constant_count scope ->
    is_Some (emit (lower e)) <-> is_Some (emit e).
  Proof.
    intros Hslot. apply Nat.ltb_lt in Hslot.
    induction e using Expr.expression_induction; cbn [lower_getattr emit_expression]; try done.
    - rewrite Hslot. cbn [emit_each]. rewrite !join_emits IHe1 IHe2.
      naive_solver.
    - rewrite !join_emits IHe (emit_arguments_lowered _ H) length_fmap //.
    - rewrite !join_emits IHe //.
    - rewrite !join_emits IHe //.
  Qed.

  Variable locals : list (Name * operand_sort).
  Local Notation infer := (expression_sort locals).

  Lemma sort_arguments_lowered args :
    Forall (λ e, infer (lower e) = infer e) args ->
    sort_each infer (lower <$> args) = sort_each infer args.
  Proof.
    induction 1 as [|e args He _ IH]; first done.
    by rewrite fmap_cons /= He IH.
  Qed.

  (* The second check preserves the scalar/reference distinction,
     including rejection when either argument has scalar sort. *)
  Theorem sort_getattr e : infer (lower e) = infer e.
  Proof.
    induction e using Expr.expression_induction; cbn [lower_getattr expression_sort]; try done.
    - cbn [sort_each]. rewrite IHe1 IHe2. destruct (infer e1) as [[]|], (infer e2) as [[]|]; done.
    - rewrite IHe (sort_arguments_lowered _ H) length_fmap //.
    - by rewrite IHe.
    - by rewrite IHe.
  Qed.
End Lower.
