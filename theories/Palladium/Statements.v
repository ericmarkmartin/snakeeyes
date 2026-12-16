From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionFrame ExpressionMachine
  WithSource StatementSlots WithTail StatementRecovery.

Module Stmt.
  (* A terminal statement uses Expr.Return. A manager statement
     also contains the code after its suite. Since every suite tries
     to return, this continuation runs only after suppression. *)
  Inductive statement (Name : Type) :=
    | End (result : Expr.statement Name)
    | With (operand : Expr.expression Name) (target : Name)
        (suite next : statement Name)
    | Attempt (suite handler : statement Name).
  Arguments End {Name} _.
  Arguments With {Name} _ _ _ _.
  Arguments Attempt {Name} _ _.

  (* Code is independent of names and runtime effects. [old] is the
     previous slot to update, when the target already existed. *)
  Inductive code :=
    | Finish (result : list instruction)
    | Manage (acquire : list instruction) (old : option nat) (suite next : code)
    | Handle (suite handler : code).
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

  (* A caught exception is visible to the handler's operations, but
     the caller's scope applies to the next statement upon return. *)
  Fixpoint evaluate_statement (s : handler_stack Id) (names : list Name) (source : Stmt.statement Name)
      : local_effect W Id Id Id :=
    match source with
    | Stmt.End result => end_action (statement_expression (api s) table names result)
    | Stmt.With operand name suite next =>
        λ xs, scoped_statement (model s) (evaluate_statement s (name::names) suite)
          (evaluate_statement s (name::names) next) (resolve name names)
          (statement_expression (api s) table names (Expr.Return operand) xs) xs
    | Stmt.Attempt suite handler =>
        attempt (evaluate_statement s names suite)
          (λ e, evaluate_statement (push_frame (Some e) s) names handler)
    end.

  Lemma statement_layout s names source : keeps_layout (evaluate_statement s names source).
  Proof.
    induction source as [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler] in s,names |- *.
    - by intros xs w out u [-> _].
    - intros xs w out u Hrun. exact (scope_keeps_layout (model s) _ _ _ _ xs w out u
        (IHbody s (name::names)) (IHnext s (name::names)) Hrun).
    - apply attempt_layout; [apply IHbody|intros; apply IHhandler].
  Qed.
End Source.
