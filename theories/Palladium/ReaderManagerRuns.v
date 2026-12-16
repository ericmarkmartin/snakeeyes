From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionExact FrameControl Segment InlineExpression JobFrame ManagerStack Phases PhaseRuns
  ManagerJobs StatementSlots Statements StatementTrace StatementRuns StatementRaise StatementConclusion
  WithTail WithTailRuns HandledProgram ReaderManager ReaderMethods.

Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition probe_leave verdict (r : api_result nat nat) :=
  match r with
  | Returned x => Returned (Completed x)
  | Raised e => resolve_exception e (tested_error verdict)
  end.

Section Program.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable w : W.
  Hypothesis Hread : exact_reads impl w.
  Variable verdict : probe_truth.
  Variable t : handler_stack nat.
  Variable work old : nat.
  Local Notation manager := (probe_model impl verdict t).
  Local Notation xs := (probe_inputs work old).
  Local Notation seen := (seen_exception t).
  Local Notation ys := (seen :: xs).
  Local Notation reason := (work_answer t work).
  Local Notation result := (probe_result verdict t work).

  Theorem probe_exact :
    transition_at (probe_action impl verdict t xs) w result w.
  Proof.
    apply (scope_completed_at manager _ _ (Some 2) _ xs w 64 seen w ys reason w
      (probe_leave verdict reason) w (ys,probe_answer verdict t work) w).
    - eapply chain_success_at with (value:=60) (mid:=w).
      + apply object_expression_at. by apply exact_local.
      + apply (probe_entered impl w Hread).
    - apply finished_at. eapply exact_call with (f:=work) (mid:=w) (xs:=[]) (ready:=w).
      + by apply exact_local.
      + apply exact_no_args.
      + apply (probe_work_at impl w Hread).
    - destruct reason as [x|e].
      + apply (probe_leaves_normal impl w Hread).
      + apply (probe_leaves_raised impl w Hread).
    - unfold probe_answer. destruct reason as [x|e]; first by intros.
      destruct verdict; try by intros.
      apply finished_at. by apply exact_local.
  Qed.

  Lemma probe_runs :
    job_effect (probe_job impl verdict t xs) w None (probe_action impl verdict t xs w) local_pending.
  Proof.
    apply (stack_statement_exact_at (probe_stack impl) t (probe_config verdict) inspect_api
      (frame_participant inspect_api probe_methods) (single_segment inspect_api probe_methods)
      (λ _,job_participant (methods_by_key impl) id)
      probe_table probe_route inactive_unavailable probe_names probe_source).
    - apply frame_returns.
    - done.
    - apply probe_checked.
  Qed.

  Theorem probe_complete out τ :
    job_finishes (probe_job impl verdict t xs) (w,None) out τ <->
      out = result ∧ τ = (w,local_pending out).
  Proof. apply (statement_conclusion _ _ _ _ _ probe_exact probe_runs). Qed.
End Program.
