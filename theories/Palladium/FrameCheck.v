From Stdlib Require Import PeanoNat.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects CodeNames.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionMachine
  ExpressionLower ExpressionOwnership FrameExpression FrameArguments FrameOperations.

(* These expressions need only rooted inputs, rooted pools and the
   open call protocol. A false result leaves room for a separate
   semantic proof, e.g. one justifying a dynamic attribute read. *)
Fixpoint call_fragment {Name} (e : Expr.expression Name) :=
  match e with
  | Expr.Local _ | Expr.Constant _ | Expr.NameLiteral _ => true
  | Expr.Call f args => call_fragment f && forallb call_fragment args
  | _ => false
  end.

Section Check.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation checked := (open_expression api table locals γ heap policy).
  Local Notation arguments := (open_arguments api table locals γ heap policy).
  Local Notation emit := (emit_expression (frame_layout table locals)).
  Implicit Types (e : Expr.expression Name) (stack : list (datum Id)) (w : W)
    (k : datum Id -> W -> Prop) (fail : Id -> W -> Prop).

  Definition checks_object e :=
    call_fragment e = true ->
    ∀ code, emit e = Some code ->
      ∀ stack w k fail, (∀ x after, k (ObjectValue x) after) ->
        (∀ err after, fail err after) -> checked e stack w k fail.

  Lemma checks_arguments args :
    Forall checks_object args ->
    forallb call_fragment args = true ->
    ∀ code, emit_each emit args = Some code ->
      ∀ stack w (k : list (datum Id) -> W -> Prop) fail,
        (∀ xs after, k (ObjectValue <$> xs) after) ->
        (∀ err after, fail err after) -> arguments args stack w k fail.
  Proof.
    induction 1 as [|e args He _ IH]; intros Hall code Hcode stack w k fail Hv Herr.
    - apply open_no_args. exact (Hv [] w).
    - apply Bool.andb_true_iff in Hall as [Hcheck Hrest].
      apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply open_argument. apply (He Hcheck a Ha); last done.
      intros x mid. apply (IH Hrest b Hb); last done.
      intros xs after. exact (Hv (x :: xs) after).
  Qed.

  Hypothesis Hlocals : ∀ i v, locals.*2 !! i = Some v -> ∃ x, v = ObjectValue x.

  (* No assumptions on callee behavior beyond the shared protocol.
     Each nested call is checked with the already evaluated operands
     below it, including all occurrences of any aliased identity. *)
  Theorem checks_expression e : checks_object e.
  Proof.
    induction e as [name|i|i|i|x name IHx IHname|f args IHf IHargs|z|x IH|x IH]
      using Expr.expression_induction;
      intros Hcheck code Hcode stack w k fail Hv Herr; try discriminate Hcheck.
    - apply fmap_Some in Hcode as (i & Hi & ->).
      have Hbound := resolve_bound name locals.*1 i Hi.
      rewrite length_fmap in Hbound.
      destruct (lookup_lt_is_Some_2 locals.*2 i) as [v Hvalue]; first by rewrite length_fmap.
      destruct (Hlocals _ _ Hvalue) as (x & ->).
      eapply open_local; [rewrite (resolve_fetch name locals i Hi); exact Hvalue|done].
    - cbn [emit_expression frame_layout] in Hcode. destruct (Nat.ltb _ _) eqn:Hlt; last done.
      apply Nat.ltb_lt in Hlt. destruct (lookup_lt_is_Some_2 _ _ Hlt) as (x & Hx).
      by eapply open_constant; [exact Hx|].
    - cbn [emit_expression frame_layout] in Hcode. destruct (Nat.ltb _ _) eqn:Hlt; last done.
      apply Nat.ltb_lt in Hlt. destruct (lookup_lt_is_Some_2 _ _ Hlt) as ([x key] & Hx).
      by eapply open_literal; [exact Hx|].
    - apply Bool.andb_true_iff in Hcheck as [Hfn Hargs].
      apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & _).
      apply open_call. apply (IHf Hfn a Ha); last done.
      intros fn mid. apply (checks_arguments _ IHargs Hargs c Hc); last done.
      intros xs after. by apply invoke_objects.
  Qed.
End Check.
