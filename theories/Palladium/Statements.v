From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionFrame ExpressionMachine
  WithSource StatementSlots WithTail StatementRecovery StatementFinally StatementRaise.

Module Stmt.
  (* Run an expression for its effects, or execute a suite which
     itself finishes with a return or raises. *)
  Inductive clause (Name Body : Type) :=
    | Run (expression : Expr.expression Name)
    | Exit (suite : Body).
  Arguments Run {Name Body} _.
  Arguments Exit {Name Body} _.

  (* A terminal statement uses Expr.Return. A manager statement
     also contains the code after its suite. Since every suite tries
     to return, this continuation runs only after suppression. *)
  Inductive statement (Name : Type) :=
    | End (result : Expr.statement Name)
    | With (operand : Expr.expression Name) (target : Name)
        (suite next : statement Name)
    | Attempt (suite handler : statement Name)
    | Finally (suite : statement Name) (cleanup : clause Name (statement Name))
    | Raise.
  Arguments End {Name} _.
  Arguments With {Name} _ _ _ _.
  Arguments Attempt {Name} _ _.
  Arguments Finally {Name} _ _.
  Arguments Raise {Name}.

  Definition tail {Name} (cleanup : clause Name (statement Name)) :=
    match cleanup with Run e => End (Expr.Return e) | Exit suite => suite end.
  Definition mode {Name Body} (cleanup : clause Name Body) :=
    match cleanup with Run _ => ResumeExit | Exit _ => OverrideExit end.

  (* The synthetic expression return is used to get a value for the
     discard step. Both arms reuse the ordinary statement rules. *)
  Lemma statement_cases {Name} (P : statement Name -> Prop) :
    (∀ result, P (End result)) ->
    (∀ op x body, P body -> ∀ next, P next -> P (With op x body next)) ->
    (∀ body, P body -> ∀ handler, P handler -> P (Attempt body handler)) ->
    (∀ body, P body -> ∀ cleanup, P (tail cleanup) -> P (Finally body cleanup)) ->
    P Raise -> ∀ source, P source.
  Proof.
    intros Hreturn Hwith Htry Hfinally Hraise. fix IH 1.
    intros [result|op x body next|body handler|body [e|cleanup]|].
    - apply Hreturn.
    - apply Hwith; apply IH.
    - apply Htry; apply IH.
    - apply Hfinally; [apply IH|apply Hreturn].
    - apply Hfinally; apply IH.
    - exact Hraise.
  Qed.

  (* Code is independent of names and runtime effects. [old] is the
     previous slot to update, when the target already existed. *)
  Inductive code :=
    | Finish (result : list instruction)
    | Manage (acquire : list instruction) (old : option nat) (suite next : code)
    | Handle (suite handler : code)
    | Ensure (policy : cleanup_mode) (suite cleanup : code)
    | Propagate.
End Stmt.

Section Expression.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.

  Definition statement_expression (names : list Name) s (xs : list Id) :=
    object_expression api table (zip names (body_inputs xs)) s.

  Definition end_action (action : list Id -> effect W Id Id) : local_effect W Id Id Id :=
    λ xs w out u, out.1 = xs ∧ action xs w out.2 u.

End Expression.

Section Source.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.

  Variable missing : inactive_service W Id.

  (* A caught exception is visible to the handler's operations, but
     the caller's scope applies to the next statement upon return. *)
  Fixpoint evaluate_statement_with (s : handler_stack Id) (names : list Name) (source : Stmt.statement Name)
      : local_effect W Id Id Id :=
    match source with
    | Stmt.Raise => bare_raise missing s
    | Stmt.End result => end_action (statement_expression (api s) table names result)
    | Stmt.With operand name suite next =>
        λ xs, scoped_statement (model s) (evaluate_statement_with s (name::names) suite)
          (evaluate_statement_with s (name::names) next) (resolve name names)
          (statement_expression (api s) table names (Expr.Return operand) xs) xs
    | Stmt.Attempt suite handler =>
        attempt (evaluate_statement_with s names suite)
          (λ e, evaluate_statement_with (push_frame (Some e) s) names handler)
    | Stmt.Finally suite cleanup =>
        guaranteed (Stmt.mode cleanup) (evaluate_statement_with s names suite) (λ prior,
          let t := exit_stack s prior in
          match cleanup with
          | Stmt.Run e => end_action (statement_expression (api t) table names (Expr.Return e))
          | Stmt.Exit tail => evaluate_statement_with t names tail
          end)
    end.

  Lemma evaluate_finally_with s names suite clause :
    evaluate_statement_with s names (Stmt.Finally suite clause) =
    guaranteed (Stmt.mode clause) (evaluate_statement_with s names suite)
      (λ prior, evaluate_statement_with (exit_stack s prior) names (Stmt.tail clause)).
  Proof. by destruct clause. Qed.

  Lemma statement_layout_with s names source : keeps_layout (evaluate_statement_with s names source).
  Proof.
    revert s names. induction source as
      [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler|
       suite IHbody clause IHcleanup|] using Stmt.statement_cases; intros s names.
    - by intros xs w out u [-> _].
    - intros xs w out u Hrun. exact (scope_keeps_layout (model s) _ _ _ _ xs w out u
        (IHbody s (name::names)) (IHnext s (name::names)) Hrun).
    - apply attempt_layout; [apply IHbody|intros; apply IHhandler].
    - rewrite evaluate_finally_with. apply guaranteed_layout; [apply IHbody|intros; apply IHcleanup].
    - by intros xs w out u (e & He & ->).
  Qed.
End Source.

Section Active.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.

  (* Existing users only need a service when an unhandled raise
     can actually be reached. This specialization has no such step. *)
  Definition evaluate_statement :=
    evaluate_statement_with (Name:=Name) api model table inactive_unavailable.

  Lemma evaluate_finally s names suite clause :
    evaluate_statement s names (Stmt.Finally suite clause) =
    guaranteed (Stmt.mode clause) (evaluate_statement s names suite)
      (λ prior, evaluate_statement (exit_stack s prior) names (Stmt.tail clause)).
  Proof. by destruct clause. Qed.

  Lemma statement_layout s names source : keeps_layout (evaluate_statement s names source).
  Proof.
    apply statement_layout_with.
  Qed.
End Active.
