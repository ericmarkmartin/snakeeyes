From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEval ExpressionEffects ExpressionFrame
  ExpressionObservations Flow FlowRuns FlowPath StatementCheck Statements.

(* Package any checked object-valued expression as a one-return
   function. This rule for possible executions is useful when an
   existing participant runs that expression on a shared stack. *)
Section Return.
  Context {W Id : Type} `{EqDecision Name}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable id : Id.
  Variable table : pools Id.
  Variable names : list Name.
  Variable e : Expr.expression Name.
  Variable xs : list Id.
  Variable code : list instruction.
  Hypothesis Hnames : NoDup names.
  Hypothesis Hsize : length xs = length names.
  Hypothesis Hcode : object_code table names (Expr.Return e) = Some code.
  Local Notation routine := (Flow.Routine id names table (Flow.Finish (Expr.Return e))).
  Local Notation locals := (zip names (body_inputs xs)).
  Local Notation run := (flow_execution routine api boolean xs).
  Local Notation action := (statement_expression api table names (Expr.Return e) xs).
  Local Notation possible := (checked_possible api table names (Expr.Return e) xs code Hsize Hcode).

  Lemma single_return w r t : run w r t <-> action w r t.
  Proof.
    have Hlower : is_Some (lower_routine routine xs).
    { destruct (object_code_valid _ _ _ _ _ Hsize Hcode) as [Hvec [Hexpr _]].
      exists (ExitRoute code). apply lower_routine_iff. split; first done.
      split; first done. split; first done.
      cbn [Flow.entry emit_flow]. by apply fmap_Some; exists code. }
    unfold flow_execution.
    change (is_Some (lower_routine routine xs) ∧
      evaluate_return api table locals Possible (Expr.Return e) w
        (λ v u, v = tagged_exit ObjectValue r ∧ u = t) <-> action w r t).
    rewrite possible. split.
    - intros [_ (y & u & H & Heq & ->)].
      by destruct y,r; try discriminate; injection Heq as <-.
    - intros H. split; first done. by exists r,t.
  Qed.

  Theorem return_as_call (op : effect W Id Id) w :
    (∀ r t, op w r t <-> run w r t) ->
    expression_path api table Possible locals e w op w.
  Proof.
    intros H k fail.
    change (evaluate_return api table locals Possible (Expr.Return e) w
      (dispatch_exit k fail) <-> observe_effect Possible op w (λ x, k (ObjectValue x)) fail).
    rewrite possible. split.
    - intros (r & t & Hr & Hpost). exists r,t. split; last by destruct r.
      by rewrite H single_return.
    - intros (r & t & Hr & Hpost). exists r,t. split; last by destruct r.
      by rewrite -single_return -H.
  Qed.
End Return.
