From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionFrame ExpressionMachine
  WithSource StatementSlots WithTail.

Module Stmt.
  (* A terminal statement uses Expr.Return. A manager statement
     also contains the code after its suite. Since every suite tries
     to return, this continuation runs only after suppression. *)
  Inductive statement (Name : Type) :=
    | End (result : Expr.statement Name)
    | With (operand : Expr.expression Name) (target : Name)
        (suite next : statement Name).
  Arguments End {Name} _.
  Arguments With {Name} _ _ _ _.

  (* Code is independent of names and runtime effects. [old] is the
     previous slot to update, when the target already existed. *)
  Inductive code :=
    | Finish (result : list instruction)
    | Manage (acquire : list instruction) (old : option nat) (suite next : code).
End Stmt.

Section Source.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable model : context_model W Id Slot Id.
  Variable table : pools Id.

  Definition statement_expression (names : list Name) s (xs : list Id) :=
    object_expression api table (zip names (body_inputs xs)) s.

  Definition end_action (action : list Id -> effect W Id Id) : local_effect W Id Id Id :=
    λ xs w out u, out.1 = xs ∧ action xs w out.2 u.

  Fixpoint evaluate_statement (names : list Name) (source : Stmt.statement Name)
      : local_effect W Id Id Id :=
    match source with
    | Stmt.End result => end_action (statement_expression names result)
    | Stmt.With operand name suite next =>
        λ xs, scoped_statement model (evaluate_statement (name::names) suite)
          (evaluate_statement (name::names) next) (resolve name names)
          (statement_expression names (Expr.Return operand) xs) xs
    end.

  Lemma statement_layout names source : keeps_layout (evaluate_statement names source).
  Proof.
    induction source as [result|operand name suite IHbody next IHnext] in names |- *.
    - by intros xs w out u [-> _].
    - intros xs w out u Hrun. exact (scope_keeps_layout model _ _ _ _ xs w out u
        (IHbody (name::names)) (IHnext (name::names)) Hrun).
  Qed.
End Source.
