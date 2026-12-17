From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower.

(* Verify that a block never consumes an operand from its caller.
   Starting at zero is essential before putting arbitrary operands
   beneath the block. This calculation only checks stack depths. *)
Fixpoint depth_after (code : list instruction) (depth : nat) :=
  match code with
  | [] => Some depth
  | op :: tail =>
      if bool_decide (arity op ≤ depth) then depth_after tail (S (depth - arity op))
      else None
  end.

Lemma depth_append prefix suffix depth mid :
  depth_after prefix depth = Some mid ->
  depth_after (prefix ++ suffix) depth = depth_after suffix mid.
Proof.
  induction prefix as [|op prefix IH] in depth |- *.
  - by intros [= ->].
  - cbn [depth_after app]. case_bool_decide; last done. by apply IH.
Qed.

Section Emit.
  Context `{EqDecision Name}.
  Variable scope : layout Name.
  Local Notation emit := (emit_expression scope).

  Definition adds_one e :=
    ∀ code, emit e = Some code -> ∀ depth, depth_after code depth = Some (S depth).

  Lemma arguments_depth args :
    Forall adds_one args ->
    ∀ code, emit_each emit args = Some code ->
      ∀ depth, depth_after code depth = Some (length args + depth).
  Proof.
    induction 1 as [|e args He _ IH]; first by intros code [= <-].
    intros code (first & rest & Hfirst & Hrest & ->)%join_code_result depth.
    rewrite (depth_append _ _ _ _ (He first Hfirst depth)) (IH rest Hrest).
    cbn [length]. f_equal. lia.
  Qed.

  Local Ltac finish_depth :=
    cbn [depth_after arity]; repeat case_bool_decide; first [lia|f_equal; lia].

  Theorem expression_depth e : adds_one e.
  Proof.
    induction e as [x|i|i|i|recv key Hrecv Hkey|f args Hf Hargs|z|e IH|e IH]
      using Expr.expression_induction; intros code Hcode depth; cbn [emit_expression] in Hcode.
    - apply fmap_Some in Hcode as (i & _ & ->). finish_depth.
    - destruct (Nat.ltb i (constant_count scope)); simplify_eq; finish_depth.
    - destruct (Nat.ltb i (name_count scope)); simplify_eq; finish_depth.
    - destruct (Nat.ltb i (name_count scope)); simplify_eq; finish_depth.
    - apply join_code_result in Hcode as (first & tail & Hr & Hk & ->).
      apply join_code_result in Hk as (second & end_code & Hk & [= <-] & ->).
      rewrite (depth_append _ _ _ _ (Hrecv first Hr depth))
        (depth_append _ _ _ _ (Hkey second Hk (S depth))).
      finish_depth.
    - apply join_code_result in Hcode as (first & tail & Hc & Hv & ->).
      apply join_code_result in Hv as (vs & end_code & Hv & [= <-] & ->).
      rewrite (depth_append _ _ _ _ (Hf first Hc depth))
        (depth_append _ _ _ _ (arguments_depth _ Hargs vs Hv (S depth))).
      finish_depth.
    - simplify_eq; finish_depth.
    - apply join_code_result in Hcode as (first & end_code & He & [= <-] & ->).
      rewrite (depth_append _ _ _ _ (IH first He depth)).
      finish_depth.
    - apply join_code_result in Hcode as (first & end_code & He & [= <-] & ->).
      rewrite (depth_append _ _ _ _ (IH first He depth)).
      finish_depth.
  Qed.
End Emit.
