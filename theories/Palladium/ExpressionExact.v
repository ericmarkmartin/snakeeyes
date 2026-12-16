From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CodeNames Length.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionEffects
  ExpressionInterop.

(* A local exact summary supports both a witness of the outcome and
   universal progress at this expression. Keep each intermediate
   world explicit so a later operand may invalidate an earlier fact. *)
Section Expressions.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).

  Definition expression_at e w out after :=
    ∀ mode k fail, evaluate api table locals mode e w k fail <->
      dispatch_exit k fail out after.

  Definition arguments_at args w out after :=
    ∀ mode k fail, evaluate_all (evaluate api table locals mode) args w k fail <->
      dispatch_exit (λ xs, k (ObjectValue <$> xs)) fail out after.

  Local Notation obj x := (Returned (ObjectValue x)).
  Local Notation result := (tagged_exit ObjectValue).

  Lemma exact_local name v w :
    fetch name locals = Some v ->
    expression_at (Expr.Local name) w (Returned v) w.
  Proof. intros H mode k fail. cbn [evaluate]. by rewrite H observe_success. Qed.

  Lemma exact_constant i x w :
    constants table !! i = Some x ->
    expression_at (Expr.Constant i) w (obj x) w.
  Proof. intros H mode k fail. cbn [evaluate]. by rewrite H observe_success. Qed.

  Lemma exact_literal i name key w :
    name_at (name_literals table) i = Some (name,key) ->
    expression_at (Expr.NameLiteral i) w (obj name) w.
  Proof.
    intros H mode k fail. cbn [evaluate]. rewrite /name_ids list_lookup_fmap.
    unfold name_at in H. by rewrite H observe_success.
  Qed.

  Lemma exact_global i name key w out after :
    name_at (name_literals table) i = Some (name,key) ->
    effect_at (resolve_global api name) w out after ->
    expression_at (Expr.Global i) w (result out) after.
  Proof.
    intros H Hrun mode k fail. cbn [evaluate]. unfold followed. rewrite /name_ids list_lookup_fmap.
    unfold name_at in H. rewrite H observe_success.
    exact (observe_at _ _ _ _ _ _ _ (lift_value_at ObjectValue _ _ _ _ Hrun)).
  Qed.

  Lemma exact_get e key w x mid name next out after :
    expression_at e w (obj x) mid ->
    expression_at key mid (obj name) next ->
    effect_at (lookup_field api x name) next out after ->
    expression_at (Expr.GetAttr e key) w (result out) after.
  Proof.
    intros Hx Hkey Hrun mode k fail. cbn [evaluate]. unfold followed.
    rewrite Hx /= Hkey /=.
    exact (observe_at _ _ _ _ _ _ _ (lift_value_at ObjectValue _ _ _ _ Hrun)).
  Qed.

  Lemma exact_no_args w : arguments_at [] w (Returned []) w.
  Proof. done. Qed.

  Lemma exact_cons e args w x mid xs after :
    expression_at e w (obj x) mid -> arguments_at args mid (Returned xs) after ->
    arguments_at (e :: args) w (Returned (x :: xs)) after.
  Proof.
    intros Hx Hargs mode k fail. cbn [evaluate_all]. unfold followed. by rewrite Hx /= Hargs /=.
  Qed.

  Lemma first_error e args w err after :
    expression_at e w (Raised err) after ->
    arguments_at (e :: args) w (Raised err) after.
  Proof. intros He mode k fail. cbn [evaluate_all]. unfold followed. by rewrite He. Qed.

  Lemma later_error e args w x mid err after :
    expression_at e w (obj x) mid -> arguments_at args mid (Raised err) after ->
    arguments_at (e :: args) w (Raised err) after.
  Proof. intros Hx He mode k fail. cbn [evaluate_all]. unfold followed. by rewrite Hx /= He. Qed.

  Lemma exact_call callee args w f mid xs ready out after :
    expression_at callee w (obj f) mid ->
    arguments_at args mid (Returned xs) ready ->
    effect_at (call_object api f xs) ready out after ->
    expression_at (Expr.Call callee args) w (result out) after.
  Proof.
    intros Hf Hargs Hrun mode k fail. cbn [evaluate]. unfold followed.
    rewrite Hf /= Hargs /dispatch_exit /call_effect as_objects_values.
    exact (observe_at _ _ _ _ _ _ _ (lift_value_at ObjectValue _ _ _ _ Hrun)).
  Qed.

  Lemma callee_error callee args w err after :
    expression_at callee w (Raised err) after ->
    expression_at (Expr.Call callee args) w (Raised err) after.
  Proof. intros Hf mode k fail. cbn [evaluate]. unfold followed. by rewrite Hf. Qed.

  Lemma argument_error callee args w f mid err after :
    expression_at callee w (obj f) mid ->
    arguments_at args mid (Raised err) after ->
    expression_at (Expr.Call callee args) w (Raised err) after.
  Proof. intros Hf He mode k fail. cbn [evaluate]. unfold followed. by rewrite Hf /= He. Qed.

  Lemma receiver_error receiver key w err after :
    expression_at receiver w (Raised err) after ->
    expression_at (Expr.GetAttr receiver key) w (Raised err) after.
  Proof. intros He mode k fail. cbn [evaluate]. unfold followed. by rewrite He. Qed.

  Lemma name_error receiver key w x mid err after :
    expression_at receiver w (obj x) mid ->
    expression_at key mid (Raised err) after ->
    expression_at (Expr.GetAttr receiver key) w (Raised err) after.
  Proof. intros Hx He mode k fail. cbn [evaluate]. unfold followed. by rewrite Hx /= He. Qed.

  Lemma exact_scalar z w :
    expression_at (Expr.Scalar z) w (Returned (ScalarValue z)) w.
  Proof. intros mode k fail. cbn [evaluate]. by rewrite observe_success. Qed.

  Lemma exact_measure receiver w x mid out after :
    expression_at receiver w (obj x) mid ->
    effect_at (raw_length api x) mid out after ->
    expression_at (Expr.RawLength receiver) w
      (tagged_exit (λ n, ScalarValue (length_Z n)) out) after.
  Proof.
    intros Hx Hrun mode k fail. cbn [evaluate]. unfold followed. rewrite Hx /=.
    exact (observe_at _ _ _ _ _ _ _ (lift_value_at (λ n, ScalarValue (length_Z n))
      _ _ _ _ Hrun)).
  Qed.

  Lemma exact_box operand w z mid out after :
    expression_at operand w (Returned (ScalarValue z)) mid ->
    effect_at (wrap_integer api z) mid out after ->
    expression_at (Expr.BoxInteger operand) w (result out) after.
  Proof.
    intros Hz Hrun mode k fail. cbn [evaluate]. unfold followed. rewrite Hz /=.
    exact (observe_at _ _ _ _ _ _ _ (lift_value_at ObjectValue _ _ _ _ Hrun)).
  Qed.

  Lemma operand_error e w err after :
    expression_at e w (Raised err) after ->
    expression_at (Expr.RawLength e) w (Raised err) after ∧
    expression_at (Expr.BoxInteger e) w (Raised err) after.
  Proof. intros He. split; intros mode k fail; cbn [evaluate]; unfold followed; by rewrite He. Qed.
End Expressions.
