From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack
  ContextManager Interop CallExecution.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionEffects
  ExpressionExact ExpressionFrame FrameControl Segment InlineExpression Phases PhaseRuns
  JobFrame ManagerStack StatementSlots StatementTrace Statements StatementRaise StatementRuns
  StatementConclusion WithTailRuns HandledProgram ReadDuring.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Section Exact.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable work reader cleanup : nat.
  Variable w : W.
  Hypothesis Hread : exact_reads impl w.
  Local Notation xs := (observed_locals work reader cleanup).
  Local Notation run t := (read_terms impl t).

  Lemma work_at t :
    transition_at (run t observed_work xs) w (xs,inspect_answer work t) w.
  Proof.
    apply finished_at. eapply exact_call with (f:=work) (mid:=w) (xs:=[]) (ready:=w).
    - by apply exact_local.
    - apply exact_no_args.
    - apply (inspect_call_at t impl t work w (Hread t)).
  Qed.

  Lemma query_at t name f :
    fetch name (zip observed_names (body_inputs xs)) = Some (ObjectValue f) ->
    transition_at (run t (Stmt.End (Expr.Return (query_reader name))) xs)
      w (xs,inspect_answer f t) w.
  Proof.
    intros H. apply finished_at.
    eapply exact_call with (f:=53) (mid:=w) (xs:=[f]) (ready:=w).
    - by apply exact_local.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply (inspect_outcome_at t impl t f w (Hread t)).
  Qed.

  Lemma during_at t :
    transition_at (run t observed_attempt xs) w (xs,recovered_read t work reader) w.
  Proof.
    have Hbody := work_at t. unfold recovered_read.
    destruct (inspect_answer work t) as [x|e].
    - by apply returned_at.
    - eapply recovered_at with (ys:=xs) (e:=e) (u:=w); first exact Hbody.
      exact (query_at (push_frame (Some e) t) "reader" reader eq_refl).
  Qed.

  Theorem observed_exact t replace :
    transition_at (run t (observed_source replace) xs) w
      (observed_result replace t work reader cleanup) w.
  Proof.
    unfold observed_source,read_terms. rewrite evaluate_finally.
    eapply finally_at with (ys:=xs) (mid:=w); first by apply during_at.
    destruct replace; exact (query_at (exit_stack t (recovered_read t work reader))
      "cleanup" cleanup eq_refl).
  Qed.

  Theorem read_completions t replace out τ :
    job_finishes (read_job impl t replace xs) (w,None) out τ <->
      out = observed_result replace t work reader cleanup ∧ τ = (w,local_pending out).
  Proof.
    apply (statement_conclusion _ _ _ _ _ (observed_exact t replace)).
    apply (stack_statement_exact_at (read_stack impl) t read_config inspect_api
      (frame_participant inspect_api inspect_frame) (single_segment inspect_api inspect_frame)
      (λ _, job_participant (methods_by_key impl) id)
      observed_pool choose_reader inactive_unavailable observed_names (observed_source replace)).
    - apply frame_returns.
    - done.
    - apply observed_checked.
  Qed.
End Exact.
