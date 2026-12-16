From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Effects CodeNames.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionMachine
  ExpressionLower SortServices Normalize NormalizeState SegmentOperands.

Section Operands.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable env : workspace Name (datum Id).
  Local Notation emit := (emit_expression (frame_layout table env)).
  Local Notation fetches := (loads api table env.*2).

  (* Loading staged operands must reproduce the argument list, in
     order, before executing exactly the original runtime action.
     The physical index of a user local may have shifted. *)
  Definition segment_for rhs op values :=
    ∀ code, emit rhs = Some code ->
      ∃ prefix actual, code = prefix ++ [actual] ∧
        fetches prefix values ∧ arity actual = arity op ∧
        (∀ policy, needs_service policy actual = needs_service policy op) ∧
        perform api table env.*2 actual values = perform api table locals.*2 op values.

  Lemma loads_read i n v code :
    stored n env i v -> emit (read_slot i) = Some code ->
    ∀ rest vs, fetches rest vs -> fetches (code ++ rest) (v::vs).
  Proof.
    intros [_ Hv] (j & Hj & ->)%fmap_Some rest vs Hrest.
    rewrite (resolve_fetch _ _ _ Hj) in Hv. apply LoadsNext; try done.
    cbn [perform]. by rewrite Hv.
  Qed.

  Lemma loads_reads n slots vs code :
    Forall2 (stored n env) slots vs ->
    emit_each emit (read_slot <$> slots) = Some code ->
    fetches code vs.
  Proof.
    intros H. induction H as [|i v slots vs Hi _ IH] in code |- *.
    - intros [= <-]. constructor.
    - intros (a & b & Ha & Hb & ->)%join_code_result.
      by eapply loads_read; [exact Hi|exact Ha|apply IH].
  Qed.

  Lemma segment_local x i :
    embedded locals env -> resolve x locals.*1 = Some i ->
    segment_for (Expr.Local (inl x)) (ReadLocal i) [].
  Proof.
    intros Henv Hi code (j & Hj & ->)%fmap_Some.
    exists [], (ReadLocal j). split; first done. split; first constructor.
    split; first done. split; first done. cbn [perform].
    by rewrite -(resolve_fetch _ _ _ Hj) Henv (resolve_fetch _ _ _ Hi).
  Qed.

  Lemma segment_constant i :
    segment_for (Expr.Constant i) (LoadConstant i) [].
  Proof.
    intros code Hcode. cbn [emit_expression frame_layout constant_count] in Hcode.
    destruct (Nat.ltb i _) eqn:H; last done. injection Hcode as <-.
    exists [], (LoadConstant i). split; first done. split; first constructor. done.
  Qed.

  Lemma segment_literal i :
    segment_for (Expr.NameLiteral i) (LoadNameLiteral i) [].
  Proof.
    intros code Hcode. cbn [emit_expression frame_layout name_count] in Hcode.
    destruct (Nat.ltb i _) eqn:H; last done. injection Hcode as <-.
    exists [], (LoadNameLiteral i). split; first done. split; first constructor. done.
  Qed.

  Lemma segment_global i x :
    name_ids (name_literals table) !! i = Some x ->
    segment_for (Expr.Global i) ResolveGlobal [ObjectValue x].
  Proof.
    intros Hi code Hcode. cbn [emit_expression frame_layout name_count] in Hcode.
    destruct (Nat.ltb i _) eqn:H; last done. injection Hcode as <-.
    exists [LoadNameLiteral i], ResolveGlobal. split; first done. split; last done.
    apply LoadsNext; try done; last constructor. cbn [perform]. by rewrite Hi.
  Qed.

  Lemma segment_scalar z :
    segment_for (Expr.Scalar z) (LoadScalar z) [].
  Proof.
    intros code [= <-]. exists [], (LoadScalar z). split; first done.
    split; first constructor. done.
  Qed.

  Lemma segment_attr n i j x key :
    stored n env i x -> stored n env j key ->
    segment_for (Expr.GetAttr (read_slot i) (read_slot j)) LookupAttribute [x;key].
  Proof.
    intros Hx Hkey code (a & b & Ha & Hb & ->)%join_code_result.
    apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
    exists (a ++ c), LookupAttribute. split; first by rewrite app_assoc.
    split; last done. eapply loads_read; [exact Hx|exact Ha|].
    rewrite -(app_nil_r c). eapply loads_read; [exact Hkey|exact Hc|constructor].
  Qed.

  Lemma segment_call n i f slots vs :
    stored n env i f -> Forall2 (stored n env) slots vs ->
    segment_for (Expr.Call (read_slot i) (read_slot <$> slots))
      (InvokeObject (length vs)) (f::vs).
  Proof.
    intros Hf Hvs code (a & b & Ha & Hb & ->)%join_code_result.
    apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
    rewrite length_fmap (Forall2_length _ _ _ Hvs).
    exists (a ++ c), (InvokeObject (length vs)). split; first by rewrite app_assoc.
    split; last done. eapply loads_read; [exact Hf|exact Ha|]. by eapply loads_reads.
  Qed.

  Lemma segment_measure n i v :
    stored n env i v -> segment_for (Expr.RawLength (read_slot i)) MeasureLength [v].
  Proof.
    intros Hv code (a & b & Ha & [= <-] & ->)%join_code_result.
    exists a, MeasureLength. split; first done. split; last done.
    rewrite -(app_nil_r a). eapply loads_read; [exact Hv|exact Ha|constructor].
  Qed.

  Lemma segment_box n i v :
    stored n env i v -> segment_for (Expr.BoxInteger (read_slot i)) MakeInteger [v].
  Proof.
    intros Hv code (a & b & Ha & [= <-] & ->)%join_code_result.
    exists a, MakeInteger. split; first done. split; last done.
    rewrite -(app_nil_r a). eapply loads_read; [exact Hv|exact Ha|constructor].
  Qed.
End Operands.
