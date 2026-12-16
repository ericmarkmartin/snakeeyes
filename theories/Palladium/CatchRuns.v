From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine Phases PhaseRuns
  ManagerControl ManagerJobs StatementSlots WithTailRuns StatementRaise StatementRecovery
  Statements StatementCheck StatementRuns CatchDecision CatchJobs CatchSlot CatchSource.

Section Machine.
  Context {W Id : Type}.
  Local Notation state := (W * option Id)%type.
  Variable jobs : handler_stack Id -> manager_jobs state Id Id Id.
  Variable run : handler_stack Id -> expression_job state Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Local Notation active e := (push_frame (Some e) s).
  Local Notation body t := (statement_job_with jobs run missing t).

  Fixpoint clauses_job e (cases : Catch.arms) : list Id ->
      sequential_job state (local_result Id Id Id) :=
    match cases with
    | Catch.Checked ops slot suite rest =>
        select_job (policy (active e)) e (λ xs, run (active e) xs ops)
          (λ b : bool, if b then arm_job slot e (body (active e) suite) else clauses_job e rest)
    | Catch.Always suite => body (active e) suite
    | Catch.Escape => raise_job missing (active e)
    end.

  Definition try_job code :=
    attempt_job (body s (Catch.suite code)) (λ e, clauses_job e (Catch.tests code)).
End Machine.

Section Runs.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Local Notation state := (W * option Id)%type.
  Variable jobs : handler_stack Id -> manager_jobs state Id Id Id.
  Variable run : handler_stack Id -> expression_job state Id.
  Variable unused : handler_stack Id -> Id -> effect W Id Id.
  Hypothesis Hjobs : ∀ s, manager_effects (model s) (unused s) (jobs s).
  Hypothesis Hrun : ∀ s (names : list Name) result code xs w,
    length xs = length names -> object_code table names result = Some code ->
    job_effect (run s xs code) w None (statement_expression (api s) table names result xs w) pending.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable names : list Name.
  Local Notation stmt := (statement_exact_with api model table jobs run unused Hjobs Hrun missing).

  Lemma clauses_exact e cases code xs w :
    length xs = length names -> check_clauses table names cases = Some code ->
    job_effect (clauses_job jobs run missing policy s e code xs) w None
      (clauses_effect api model table missing policy s names e cases xs w) local_pending.
  Proof.
    intros Hlen. revert code w. induction cases as [guard target suite rest IH|suite|]; intros code w Hcheck.
    - apply check_guard in Hcheck as (ops & body & tail & -> & _ & Hg & Hb & Htail).
      apply select_exact; first by apply Hrun.
      intros [|] u; last by apply IH.
      apply arm_exact. apply stmt; last done. by apply arm_length.
    - apply fmap_Some in Hcheck as (body & Hb & ->). by apply stmt.
    - injection Hcheck as <-. apply raise_exact.
  Qed.

  Theorem try_exact source code xs w :
    check_try table names (length xs) source = Some code ->
    job_effect (try_job jobs run missing policy s code xs) w None
      (try_effect api model table missing policy s names source xs w) local_pending.
  Proof.
    intros Hchecked. apply check_try_valid in Hchecked as [Hbody Hcases].
    apply parameters_valid in Hbody as (_ & Hlen & Hb).
    apply attempt_exact; first by apply stmt.
    intros ys e u Hrun'.
    have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hrun'.
    apply clauses_exact; last done. by rewrite He Hlen.
  Qed.
End Runs.
