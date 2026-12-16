From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine Phases ManagerControl ManagerJobs
  StatementSlots StatementRuns Statements StatementCheck StatementRecovery StatementRaise
  CatchDecision CatchJobs CatchSlot CatchSource CatchRuns CatchTyping
  NestedCatch NestedCatchRuns NestedCatchWP.

(* Compatibility of the original, single-list frontend with
   arbitrarily nested suites, including its negative checks. *)
Fixpoint lift_handlers {Name} (cs : Catch.clauses Name) : Suite.handlers Name :=
  match cs with
  | Catch.Guard guard name body rest =>
      Suite.Guard guard name (Suite.Leaf body) (lift_handlers rest)
  | Catch.Otherwise body => Suite.Always (Suite.Leaf body)
  | Catch.Unhandled => Suite.Escape
  end.
Definition lift_try {Name} (source : Catch.statement Name) : Suite.source Name :=
  Suite.Try (Suite.Leaf (Catch.protected source)) (lift_handlers (Catch.handlers source)).

Fixpoint lift_arms (code : Catch.arms) : Suite.arms :=
  match code with
  | Catch.Checked ops flag body rest =>
      Suite.Guard ops flag (Suite.Leaf body) (lift_arms rest)
  | Catch.Always body => Suite.Always (Suite.Leaf body)
  | Catch.Escape => Suite.Escape
  end.
Definition lift_try_code code : Suite.code :=
  Suite.Try (Suite.Leaf (Catch.suite code)) (lift_arms (Catch.tests code)).

Section Source.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : handler_stack Id -> list Id -> list instruction -> W -> Prop.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable names : list Name.
  Local Notation active e := (push_frame (Some e) s).

  Lemma lift_handlers_checked (cs : Catch.clauses Name) :
    check_handlers table names (lift_handlers cs) = lift_arms <$> check_clauses table names cs.
  Proof.
    induction cs as [op name body rest IH|body|]; last done.
    - cbn [lift_handlers check_handlers check_suite check_clauses]. rewrite IH.
      destruct (arm_fresh name names); last done.
      destruct (object_code table names (Expr.Return op)); last done.
      destruct (check_statement table (arm_names name names) body); last done.
      by destruct (check_clauses table names rest).
    - cbn [lift_handlers check_handlers check_suite check_clauses].
      by destruct (check_statement table names body).
  Qed.

  Theorem lift_try_checked argc (source : Catch.statement Name) :
    lower_suite table names argc (lift_try source) =
      lift_try_code <$> check_try table names argc source.
  Proof.
    destruct source as [body cs]. unfold lower_suite, lift_try, check_try.
    cbn [Catch.protected Catch.handlers check_suite check_handlers].
    fold (check_handlers table names).
    unfold check_parameters. case_bool_decide; last by destruct cs.
    destruct (check_statement table names body) as [first|]; last by destruct cs.
    unfold mbind, option_bind. cbn [fmap option_fmap]. rewrite lift_handlers_checked.
    destruct (check_clauses table names cs) eqn:Hcs; destruct cs; rewrite ?Hcs; done.
  Qed.

  (* Induct over the entire family of continuations indexed by e.
     This yields equality of relations without extensionality. *)
  Lemma lift_handlers_effect cs :
    (λ e, handler_effect api model table missing policy (active e) names e (lift_handlers cs)) =
    (λ e, clauses_effect api model table missing policy s names e cs).
  Proof.
    induction cs as [guard target body rest IH| |]; try done.
    exact (f_equal (λ k : Id -> local_effect W Id Id Id, λ e,
      select_catch (policy (active e)) e
        (statement_expression (api (active e)) table names (Expr.Return guard))
        (λ b : bool, if b then arm_effect (arm_slot target) e
          (evaluate_statement_with api model table missing (active e) (arm_names target names) body)
        else k e)) IH).
  Qed.

  Theorem lift_try_effect source :
    suite_effect api model table missing policy s names (lift_try source) =
    try_effect api model table missing policy s names source.
  Proof. by apply (f_equal (attempt _)), lift_handlers_effect. Qed.

  Lemma lift_handlers_ready e cs code xs w :
    handler_needs api model table needs missing policy (active e) names e
      (lift_handlers cs) (lift_arms code) xs w <->
    clauses_need api model table needs missing policy s names e cs code xs w.
  Proof.
    revert code w. induction cs as [guard target body rest IH| |];
      intros [ops slot first following| |] w; try done.
    cbn [lift_handlers lift_arms handler_needs suite_needs clauses_need].
    by setoid_rewrite IH.
  Qed.

  Theorem lift_try_ready source code xs w :
    suite_needs api model table needs missing policy s names
      (lift_try source) (lift_try_code code) xs w <->
    try_needs api model table needs missing policy s names source code xs w.
  Proof.
    cbn [lift_try lift_try_code suite_needs]. by setoid_rewrite lift_handlers_ready.
  Qed.
End Source.

Section Machine.
  Context {W Id : Type}.
  Local Notation state := (W * option Id)%type.
  Variable jobs : handler_stack Id -> manager_jobs state Id Id Id.
  Variable run : handler_stack Id -> expression_job state Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Local Notation active e := (push_frame (Some e) s).
  Local Notation job := (list Id -> sequential_job state (local_result Id Id Id))%type.

  Lemma lift_arms_job code :
    (λ e, handler_job jobs run missing policy (active e) e (lift_arms code)) =
    (λ e, clauses_job jobs run missing policy s e code).
  Proof.
    induction code as [ops slot body rest IH| |]; try done.
    exact (f_equal (λ k : Id -> job, λ e,
      select_job (policy (active e)) e (λ xs, run (active e) xs ops)
        (λ b : bool, if b then arm_job slot e
          (statement_job_with jobs run missing (active e) body) else k e)) IH).
  Qed.

  Theorem lift_try_job code :
    suite_job jobs run missing policy s (lift_try_code code) =
    try_job jobs run missing policy s code.
  Proof. by apply (f_equal (attempt_job _)), lift_arms_job. Qed.
End Machine.
