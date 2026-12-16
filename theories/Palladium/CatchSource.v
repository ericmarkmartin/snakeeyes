From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine StatementSlots
  StatementRaise StatementRecovery Statements StatementCheck CatchDecision CatchJobs CatchSlot.

Module Catch.
  (* Each guard is an object expression. A bare except can occur
     only as the last clause. Exhausting the list re-raises. *)
  Inductive clauses (Name : Type) :=
    | Guard (guard : Expr.expression Name) (target : option Name) (body : Stmt.statement Name) (rest : clauses Name)
    | Otherwise (body : Stmt.statement Name)
    | Unhandled.
  Arguments Guard {Name} _ _ _ _.
  Arguments Otherwise {Name} _.
  Arguments Unhandled {Name}.

  Definition When {Name} (guard : Expr.expression Name) := Guard guard None.
  Definition WhenAs {Name} (guard : Expr.expression Name) name := Guard guard (Some name).

  Record statement (Name : Type) := Try {
    protected : Stmt.statement Name;
    handlers : clauses Name
  }.
  Arguments Try {Name} _ _.
  Arguments protected {Name} _.
  Arguments handlers {Name} _.

  Inductive arms :=
    | Checked (ops : list instruction) (slot : bool) (body : Stmt.code) (rest : arms)
    | Always (body : Stmt.code)
    | Escape.
  Definition Check ops := Checked ops false.
  Definition CheckAs ops := Checked ops true.
  Record code := Compiled { suite : Stmt.code; tests : arms }.
End Catch.

Section Source.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable names : list Name.
  Local Notation active e := (push_frame (Some e) s).
  Local Notation body t := (evaluate_statement_with api model table missing t names).

  (* Target expressions run in order, with the original failure
     visible and the pending indicator clear. The next test observes
     the world left by the previous nonmatching guard. *)
  Fixpoint clauses_effect e (cs : Catch.clauses Name) : local_effect W Id Id Id :=
    match cs with
    | Catch.Guard guard target suite rest =>
        select_catch (policy (active e)) e
          (statement_expression (api (active e)) table names (Expr.Return guard))
          (λ b : bool, if b then arm_effect (arm_slot target) e
            (evaluate_statement_with api model table missing (active e) (arm_names target names) suite)
          else clauses_effect e rest)
    | Catch.Otherwise suite => body (active e) suite
    | Catch.Unhandled => bare_raise missing (active e)
    end.

  Definition try_effect (source : Catch.statement Name) :=
    attempt (body s (Catch.protected source)) (λ e, clauses_effect e (Catch.handlers source)).
End Source.

Section Check.
  Context `{EqDecision Name} {Id : Type}.
  Variable table : pools Id.
  Variable names : list Name.

  Fixpoint check_clauses (cs : Catch.clauses Name) :=
    match cs with
    | Catch.Guard guard target suite rest =>
        if arm_fresh target names then
          object_code table names (Expr.Return guard) ≫= λ ops,
          check_statement table (arm_names target names) suite ≫= λ body,
          Catch.Checked ops (arm_slot target) body <$> check_clauses rest
        else None
    | Catch.Otherwise suite => Catch.Always <$> check_statement table names suite
    | Catch.Unhandled => Some Catch.Escape
    end.

  Lemma check_guard guard target suite rest arms :
    check_clauses (Catch.Guard guard target suite rest) = Some arms <->
    ∃ ops body tail, arms = Catch.Checked ops (arm_slot target) body tail ∧
      arm_fresh target names = true ∧ object_code table names (Expr.Return guard) = Some ops ∧
      check_statement table (arm_names target names) suite = Some body ∧
      check_clauses rest = Some tail.
  Proof.
    cbn [check_clauses]. destruct (arm_fresh target names); last first.
    { split; [discriminate|by intros (ops & body & tail & _ & [=] & _)]. }
    rewrite bind_Some. split.
    - intros (ops & Hguard & Hrest).
      apply bind_Some in Hrest as (body & Hsuite & Htail).
      apply fmap_Some in Htail as (tail & Hcheck & ->). by exists ops,body,tail.
    - intros (ops & body & tail & -> & _ & Hguard & Hsuite & Htail).
      exists ops. by rewrite Hsuite Htail.
  Qed.

  Lemma check_when guard suite rest arms :
    check_clauses (Catch.When guard suite rest) = Some arms <->
    ∃ ops body tail, arms = Catch.Check ops body tail ∧
      object_code table names (Expr.Return guard) = Some ops ∧
      check_statement table names suite = Some body ∧
      check_clauses rest = Some tail.
  Proof.
    unfold Catch.When, Catch.Check. rewrite check_guard.
    cbn [arm_slot arm_names arm_fresh]. naive_solver.
  Qed.

  Definition check_try argc (source : Catch.statement Name) :=
    match Catch.handlers source with
    | Catch.Unhandled => None
    | cases => check_parameters table names argc (Catch.protected source) ≫= λ code,
        Catch.Compiled code <$> check_clauses cases
    end.

  Lemma check_try_valid argc source code :
    check_try argc source = Some code ->
    check_parameters table names argc (Catch.protected source) = Some (Catch.suite code) ∧
    check_clauses (Catch.handlers source) = Some (Catch.tests code).
  Proof.
    unfold check_try. destruct (Catch.handlers source); last discriminate;
      rewrite bind_Some; intros (body_code & Hcheck & Hrest);
      apply fmap_Some in Hrest as (arms & Hcases & ->); done.
  Qed.
End Check.
