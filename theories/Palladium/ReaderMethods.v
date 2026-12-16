From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace ExceptionStack
  ContextManager Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionExact
  FrameControl FrameExact ReturnInvoke ManagerStack ManagerTrace ManagerSimple
  JobFrame HandledProgram ReaderManager.

Local Open Scope nat_scope.

Section Methods.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable w : W.
  Hypothesis Hread : exact_reads impl w.
  Local Notation python := (frame_participant (W:=W) inspect_api probe_methods).
  Local Notation native := (job_participant (methods_by_key impl) id).
  Local Notation calls t := (call (stack_semantics (probe_stack impl t))).

  Lemma probe_nullary t f : f ≠ 62 ->
    effect_at (calls t f []) w (inspect_answer f t) w.
  Proof.
    intros Hother. apply (reader_call_at t impl (probe_route t) python t f w); last by apply Hread.
    unfold probe_route. repeat case_bool_decide; naive_solver.
  Qed.

  Lemma probe_invoke t k f xs :
    probe_route t f xs w = PythonFrame k ->
    effect_at (calls t f xs) w (Returned (seen_exception t)) w.
  Proof.
    intros Hsel.
    have Hframe : (k = ProbeEntry ∧ xs = []) ∨ (k = ProbeExit ∧ length xs = 3).
    { unfold probe_route in Hsel. repeat case_bool_decide; naive_solver. }
    intros out u.
    transitivity (calls t 52 [] w out u).
    - eapply (python_invoke (probe_route t) inspect_api probe_methods native k f xs w
        (Expr.Constant 0) [] 52 [] w w); first done.
      + destruct Hframe as [[-> ->]|[-> Hlen]]; first by eexists; reflexivity.
        destruct xs as [|a [|b [|c [|d rest]]]]; try discriminate. by eexists; reflexivity.
      + by destruct k.
      + apply exact_constant. by destruct k.
      + apply exact_no_args.
    - apply (probe_nullary t 52 ltac:(done)).
  Qed.

  Lemma probe_work_at t f :
    effect_at (calls t f []) w (work_answer t f) w.
  Proof.
    unfold work_answer. case_bool_decide as Hf; last by apply probe_nullary.
    subst f. apply (probe_invoke t ProbeEntry 62 [] eq_refl).
  Qed.

  Variable verdict : probe_truth.
  Variable t : handler_stack nat.
  Local Notation manager := (probe_model impl verdict t).

  Lemma probe_entered :
    effect_at (enter_context manager 60) w (Returned (64,seen_exception t)) w.
  Proof.
    eapply (enter_success_at manager 60 62 64 w w).
    - have Hbind := direct_binding_exact (probe_config verdict) (probe_stack impl) t ltac:(by intros).
      eapply (capture_at _ _ _ _ _ w w).
      + intros r u. by rewrite Hbind.
      + intros r u. by rewrite Hbind.
      + done.
    - exact (probe_invoke t ProbeEntry 62 [] eq_refl).
  Qed.

  Lemma probe_leaves_normal (x : nat) :
    effect_at (leave_context manager 64 (Returned x)) w (Returned (Completed x)) w.
  Proof.
    have Hcall : effect_at (invoke_exit manager 64 (exit_args manager w (Returned x)))
        w (Returned (seen_exception t)) w :=
      probe_invoke t ProbeExit 64 [12;12;12] eq_refl.
    intros r u. rewrite (leaving_at _ _ _ _ _ _ Hcall).
    change (r = Returned (Completed x) ∧ (∃ v,v = w ∧ u = v) <->
      r = Returned (Completed x) ∧ u = w). naive_solver.
  Qed.

  (* The exit reads the current error. The equality test in the
     truth service is justified from this read, even when the
     previous handler had a distinct active identity. *)
  Lemma probe_leaves_raised e :
    effect_at (leave_context manager 64 (Raised e)) w
      (@resolve_exception nat nat e (tested_error verdict)) w.
  Proof.
    have Hcall : effect_at (invoke_exit manager 64 (exit_args manager w (@Raised nat nat e)))
        w (Returned e) w :=
      probe_invoke (push_frame (Some e) t) ProbeExit 64 [16;e;12] eq_refl.
    intros r u. rewrite (leaving_at _ _ _ _ _ _ Hcall).
    cbn [finish_exit finish_handling test_exit_result probe_model stack_context
      probe_config exit_verdict]. rewrite Nat.eqb_refl. naive_solver.
  Qed.
End Methods.
