From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack ContextManager Interop
  CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionExact ExpressionEval
  FrameControl Segment InlineExpression JobFrame PhaseRuns ManagerStack ManagerTrace ManagerSimple
  ManagerJobs ManagerStackRuns ManagerTest StatementSlots StatementRaise Statements StatementCheck StatementRuns
  StatementTrace StatementConclusion WithTailRuns HandledProgram DirectManagers ReaderManager
  ReaderMethods ReaderManagerRuns VerdictJob CheckedVerdict.

Local Open Scope nat_scope.

(* Compare all paths to the original service-level specification.
   Raising the same exception and declining suppression have the
   same final identity. Their intermediate operations differ. *)
Definition projected_verdict mode :=
  match mode with
  | ReturnBoolean true => AcceptError
  | ReturnBoolean false | FailCheck => DeclineError
  | ReturnActive => FailTruth
  end.
Definition selected_work (normal : bool) := if normal then 52 else 56.

Section Manager.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable mode : check_body.
  Local Notation stack := (probe_stack impl).
  Definition test_profile t : manager_services W nat unit :=
    ManagerServices (direct_attributes (λ _,probe_heap)) (λ _ _ _,16) 12 (λ _ _,70) (λ _ _,None)
      (check_test impl mode t).
  Definition test_model t := stack_context stack t (test_profile t).
  Definition test_calls t := install_test (manager_calls stack t (test_profile t) 12)
    (test_code impl mode t).
  Definition tested_action t :=
    evaluate_statement (probe_effective impl) test_model probe_table t probe_names probe_source.
  Definition tested_job t := statement_job test_calls
    (λ s xs,inline_job (stack s) id probe_table (body_inputs xs)) t probe_ops.

  Theorem tested_runs t xs w :
    length xs = 3 ->
    job_effect (tested_job t xs) w None (tested_action t xs w) local_pending.
  Proof.
    intros Hlen.
    have Hjobs : ∀ s, manager_effects (test_model s) (stack_block stack s 12) (test_calls s).
    { intros s. apply (install_test_effects _ _ _ _ (stack_manager_effects stack s (test_profile s) 12)).
      intros. apply test_effect. }
    apply (stack_statement_using stack t inspect_api
      (frame_participant inspect_api probe_methods) (single_segment inspect_api probe_methods)
      (λ _,job_participant (methods_by_key impl) id) probe_table test_model test_calls
      (λ s,stack_block stack s 12) Hjobs probe_route inactive_unavailable probe_names probe_source).
    - apply frame_returns.
    - done.
    - rewrite Hlen. apply probe_checked.
  Qed.

  Variable w : W.
  Hypothesis Hread : exact_reads impl w.
  Variable t : handler_stack nat.
  Local Notation manager := (test_model t).

  Lemma test_entered :
    effect_at (enter_context manager 60) w (Returned (64,seen_exception t)) w.
  Proof.
    eapply (enter_success_at manager 60 62 64 w w).
    - have Hbind := direct_binding_exact (test_profile t) stack t ltac:(by intros).
      eapply (capture_at _ _ _ _ _ w w).
      + intros r u. by rewrite Hbind.
      + intros r u. by rewrite Hbind.
      + done.
    - exact (probe_invoke impl w Hread t ProbeEntry 62 [] eq_refl).
  Qed.

  Lemma checked_exit :
    effect_at (leave_context manager 64 (Raised 13)) w
      (@resolve_exception nat nat 13 (checked_answer mode)) w.
  Proof.
    have Hcall : effect_at (invoke_exit manager 64 (exit_args manager w (@Raised nat nat 13)))
        w (Returned 13) w :=
      probe_invoke impl w Hread (push_frame (Some 13) t) ProbeExit 64 [70;13;12] eq_refl.
    intros r u. rewrite (leaving_at _ _ _ _ _ _ Hcall).
    cbn [finish_exit finish_handling test_exit_result test_model stack_context
      test_profile exit_verdict]. split.
    - intros (v & a & Hverdict & -> & ->). by apply (check_result impl mode w Hread t) in Hverdict as [-> ->].
    - intros [-> ->]. exists (checked_answer mode),w. split; last done.
      by apply (check_result impl mode w Hread t).
  Qed.

  Variable normal : bool.
  Variable old : nat.
  Local Notation profile := (projected_verdict mode).
  Local Notation work := (selected_work normal).
  Local Notation xs := (probe_inputs work old).
  Local Notation seen := (seen_exception t).
  Local Notation ys := (seen :: xs).
  Local Notation reason := (work_answer t work).
  Local Notation result := (probe_result profile t work).

  Theorem tested_exact : transition_at (tested_action t xs) w result w.
  Proof.
    apply (scope_completed_at manager _ _ (Some 2) _ xs w 64 seen w ys reason w
      (probe_leave profile reason) w (ys,probe_answer profile t work) w).
    - eapply chain_success_at with (value:=60) (mid:=w).
      + apply object_expression_at. by apply exact_local.
      + apply test_entered.
    - apply finished_at. eapply exact_call with (f:=work) (mid:=w) (xs:=[]) (ready:=w).
      + by apply exact_local.
      + apply exact_no_args.
      + apply (probe_work_at impl w Hread).
    - destruct normal.
      + have Hcall : effect_at (invoke_exit manager 64 (exit_args manager w (@Returned nat nat seen)))
          w (Returned seen) w := probe_invoke impl w Hread t ProbeExit 64 [12;12;12] eq_refl.
        intros r u. rewrite (leaving_at _ _ _ _ _ _ Hcall).
        change (r = Returned (Completed seen) ∧ (∃ v,v = w ∧ u = v) <->
          r = Returned (Completed seen) ∧ u = w). naive_solver.
      + have Hexit := checked_exit. destruct mode as [[]| |]; exact Hexit.
    - destruct normal; first by intros.
      destruct mode as [[]| |]; try by intros. apply finished_at. by apply exact_local.
  Qed.

  Theorem tested_complete out τ :
    job_finishes (tested_job t xs) (w,None) out τ <->
      out = result ∧ τ = (w,local_pending out).
  Proof. exact (statement_conclusion _ _ _ _ _ tested_exact (tested_runs t xs w eq_refl) out τ). Qed.

  Theorem tested_agrees r τ :
    job_finishes (tested_job t xs) (w,None) r τ <->
    job_finishes (probe_job impl profile t xs) (w,None) r τ.
  Proof.
    exact (iff_trans (tested_complete r τ)
      (iff_sym (probe_complete impl w Hread profile t work old r τ))).
  Qed.
End Manager.
