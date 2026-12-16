From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionFrame
  Block BlockCompiler Normalize NormalizeState NormalizePlan.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Variable locals : list (Name * datum Id).
  Local Notation source := (evaluate api table locals mode).
  Local Notation target env := (evaluate (Name:=temporary Name) api table env mode).

  Lemma read_stored n env i v w k fail :
    stored (Name:=Name) n env i v ->
    (target env (read_slot i) w k fail <-> k v w).
  Proof.
    intros [_ H]. cbn [read_slot evaluate]. rewrite H. apply observe_success.
  Qed.

  Lemma read_stored_all n env slots vs w k fail :
    Forall2 (stored (Name:=Name) n env) slots vs ->
    (evaluate_all (target env) (read_slot <$> slots) w k fail <-> k vs w).
  Proof.
    intros H. induction H as [|i v slots vs Hi _ IH] in k |- *; first done.
    cbn [fmap list_fmap map evaluate_all]. unfold followed. rewrite (read_stored _ _ _ _ _ _ _ Hi).
    apply IH.
  Qed.

  (* The induction covers calls of arbitrary arity, with one sequencing
     lemma for the callee and all dynamic argument computations. *)
  Theorem normalized_plan e n before :
    embedded locals before ->
    implements_plan api table mode (normalize e) (source e) stored n before.
  Proof.
    revert n before. induction e as [name|i|i|i|x key IHx IHkey|f args IHf IHargs|z|x IH|s IH]
      using Expr.expression_induction;
      intros n before Henv; cbn [normalize evaluate].
    - apply assign_plan. intros w k fail. cbn [evaluate]. by rewrite Henv.
    - by apply assign_plan.
    - by apply assign_plan.
    - by apply assign_plan.
    - eapply splice_plan; first by apply IHx.
      intros mid v Hg Hv. eapply splice_plan.
      + apply IHkey. by eapply grows_embedded.
      + intros after y Hmore Hy. apply assign_plan. intros w k fail.
        cbn [evaluate]. unfold followed.
        rewrite (read_stored _ _ _ _ _ _ _ (grows_stored _ _ _ _ _ _ Hmore Hv)).
        by rewrite (read_stored _ _ _ _ _ _ _ Hy).
    - eapply splice_plan; first by apply IHf.
      intros mid fv Hg Hf. eapply splice_plan.
      + apply schedule_plan. rewrite Forall_forall in IHargs. rewrite Forall_forall.
        intros arg Ha m next Hmore. apply (IHargs arg Ha).
        eapply grows_embedded; first exact Hmore. by eapply grows_embedded.
      + intros after vs Hmore Hvs. apply assign_plan. intros w k fail.
        cbn [evaluate]. unfold followed.
        rewrite (read_stored _ _ _ _ _ _ _ (grows_stored _ _ _ _ _ _ Hmore Hf)).
        by rewrite (read_stored_all _ _ _ _ _ _ _ Hvs).
    - by apply assign_plan.
    - eapply splice_plan; first by apply IH. intros mid v Hg Hv.
      apply assign_plan. intros w k fail. cbn [evaluate]. unfold followed.
      by rewrite (read_stored _ _ _ _ _ _ _ Hv).
    - eapply splice_plan; first by apply IH. intros mid v Hg Hv.
      apply assign_plan. intros w k fail. cbn [evaluate]. unfold followed.
      by rewrite (read_stored _ _ _ _ _ _ _ Hv).
  Qed.
End Source.

Section Correctness.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable mode : observation.
  Variable b : expression_body Name Id.
  Local Notation table := (body_pool b).

  Theorem normalized_source xs w post :
    evaluate_block api mode (normalize_body b) xs w post <->
    evaluate_return api table (body_locals b xs) mode (body_statement b) w post.
  Proof.
    unfold evaluate_block, normalize_body. destruct (body_statement b) as [e].
    cbn [returning initializers body_statement body_pool body_locals formals evaluate_return].
    rewrite -(app_nil_r (statements _)).
    apply (normalized_plan api table mode (body_locals b xs) e 0 _ (embedded_zip _ _)).
    intros after v u _ Hv. cbn [evaluate_bindings evaluate_return].
    exact (read_stored api table mode _ _ _ _ u
      (λ x, post (Returned x)) (λ e, post (Raised e)) Hv).
  Qed.

  Theorem normalized_machine xs program w post :
    lower_block (normalize_body b) xs = Some program ->
    (run_segments api table mode program (body_inputs xs) w post <->
     evaluate_return api table (body_locals b xs) mode (body_statement b) w post).
  Proof.
    intros H. rewrite -normalized_source (compile_block api mode _ _ _ _ _ H).
    by unfold normalize_body; destruct (body_statement b).
  Qed.
End Correctness.
