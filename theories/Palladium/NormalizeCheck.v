From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame OperandSort ExpressionSort
  SortCheck Block BlockCheck StaticEval StaticBlock Normalize NormalizeState NormalizeStaticPlan.

Lemma static_arguments `{EqDecision Name} nc nn (env : list (Name * operand_sort)) args :
  static_each nc nn env args = sort_each (static_eval nc nn env) args.
Proof. induction args; first done. by rewrite static_cons IHargs. Qed.

Section Analysis.
  Context `{EqDecision Name}.
  Variable nc nn : nat.
  Variable locals : list (Name * operand_sort).

  Lemma static_read n env i v :
    stored (Name:=Name) n env i v ->
    static_eval nc nn env (read_slot i) = Some v.
  Proof. intros [_ Hv]. by rewrite /read_slot static_local. Qed.

  Lemma static_reads n env slots vs :
    Forall2 (stored (Name:=Name) n env) slots vs ->
    static_each nc nn env (read_slot <$> slots) = Some vs.
  Proof.
    induction 1; first done. rewrite fmap_cons static_cons IHForall2.
    by rewrite (static_read _ _ _ _ H).
  Qed.

  Theorem checked_plan e n before :
    embedded locals before ->
    checks_plan nc nn (normalize e) (static_eval nc nn locals e) stored n before.
  Proof.
    revert n before. induction e as [name|i|i|i|x key IHx IHkey|f args IHf IHargs|z|x IH|s IH]
      using Expr.expression_induction;
      intros n before Henv; cbn [normalize].
    - apply checks_assign. by rewrite !static_local Henv.
    - by apply checks_assign.
    - by apply checks_assign.
    - by apply checks_assign.
    - rewrite static_attribute. eapply checks_splice; first by apply IHx.
      intros mid v Hg Hv. eapply checks_splice.
      + apply IHkey. by eapply grows_embedded.
      + intros after y Hmore Hy. apply checks_assign.
        rewrite static_attribute (static_read _ _ _ _ (grows_stored _ _ _ _ _ _ Hmore Hv)).
        by rewrite (static_read _ _ _ _ Hy).
    - rewrite static_invoke static_arguments. eapply checks_splice; first by apply IHf.
      intros mid fv Hg Hf. eapply checks_splice.
      + apply checks_schedule. rewrite Forall_forall in IHargs. rewrite Forall_forall.
        intros arg Ha m next Hmore. apply (IHargs arg Ha).
        eapply grows_embedded; first exact Hmore. by eapply grows_embedded.
      + intros after vs Hmore Hvs. apply checks_assign.
        rewrite static_invoke (static_read _ _ _ _ (grows_stored _ _ _ _ _ _ Hmore Hf)).
        by rewrite (static_reads _ _ _ _ Hvs).
    - by apply checks_assign.
    - rewrite static_measure. eapply checks_splice; first by apply IH.
      intros mid v Hg Hv. apply checks_assign.
      by rewrite static_measure (static_read _ _ _ _ Hv).
    - rewrite static_box. eapply checks_splice; first by apply IH.
      intros mid v Hg Hv. apply checks_assign.
      by rewrite static_box (static_read _ _ _ _ Hv).
  Qed.

  Corollary static_normalized e before :
    embedded locals before ->
    static_result nc nn (statements (normalize e 0)) before
      (Expr.Return (read_slot (result_slot (normalize e 0)))) =
    static_eval nc nn locals e.
  Proof.
    intros Henv. have H := checked_plan e 0 before Henv.
    unfold checks_plan in H. unfold static_result.
    destruct (static_bindings _ _ _ _), (static_eval nc nn locals e); try done.
    apply (static_read _ _ _ _ (proj2 H)).
  Qed.
End Analysis.

Section Checking.
  Context `{EqDecision Name} {Id : Type}.
  Variable b : expression_body Name Id.

  Theorem normalized_analysis argc :
    fst <$> analyze_block (normalize_body b) argc =
    fst <$> analyze_block (Block [] b) argc.
  Proof.
    rewrite !static_block /normalize_body. cbn [returning initializers].
    destruct (body_statement b) as [e].
    cbn [returning initializers formals body_pool body_statement].
    have Hparams : NoDup ((@inl Name nat) <$> formals b) <-> NoDup (formals b).
    { apply NoDup_fmap. by intros x y [=]. }
    rewrite length_fmap. case_bool_decide; case_bool_decide; try tauto.
    apply static_normalized, embedded_zip.
  Qed.

  Theorem normalized_object argc :
    is_Some (object_block (normalize_body b) argc) <-> is_Some (analyze_frame b argc).
  Proof.
    rewrite static_frame -normalized_analysis /object_block.
    destruct (analyze_block _ _) as [[[|] program]|]; naive_solver.
  Qed.
End Checking.
