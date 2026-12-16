From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects Errors ExceptionFields
  ExceptionStack ContextManager.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  Segment FrameControl ScopedCompletion StackFailure StatementSlots StatementLink WithTailRuns
  StageJob PrimitiveJob CatchStack CatchHeap CatchHeapWP CatchProgram CatchReady
  CatchLocal CatchLocalTrace CatchLocalSafety CaptureReport CaptureStatement CatchReport
  ClearContext ClearAfter ClearStatement.

Local Open Scope nat_scope.

Definition local_packet c :=
  capture_packet catch_fields (Link ContextLink) (bound_after c) (local_pending (bound_result c)).
Definition local_report c := (bound_result c,local_packet c).
Definition read_local c := observe_job context_job (bound_program (bound_args c)).
Definition unlink_local c := clear_after (read_local c) logical_clear.
Definition local_fixed := fixed_slots bound_identity catch_table.

Lemma local_instance c e :
  local_pending (bound_result c) = Some e ->
  instance_of (view clearing_fields) (bound_after c) e = Some e.
Proof. by destruct c; intros [= <-]. Qed.

Lemma detached_context c : after_clear (bound_after c) (local_report c) = unlinked.
Proof. by destruct c. Qed.

Lemma read_local_finishes c out σ :
  job_finishes (read_local c) (unlinked,None) out σ <->
    out = local_report c ∧ σ = (bound_after c,None).
Proof.
  destruct out as [r p]. rewrite /read_local observe_finishes. split.
  - intros (mid & Hwork & Hpacket).
    apply bound_finishes in Hwork as [-> ->].
    by apply context_capture_finishes in Hpacket as [-> ->].
  - intros [[= -> ->] ->].
    exists (bound_after c,local_pending (bound_result c)). split; first by apply bound_finishes.
    by apply context_capture_finishes.
Qed.

Lemma logical_clear_finishes w (r : reported_result nat) τ :
  match r.2.1 with
    | Some e => job_finishes (logical_clear e) (w,None) tt τ
    | None => τ = (w,None)
  end <-> τ = (after_clear w r,None).
Proof. destruct r as [out [[e|] old]]; last done. cbn [fst snd after_clear]. unfold logical_clear. by rewrite primitive_run. Qed.

Theorem unlink_local_finishes c out σ :
  job_finishes (unlink_local c) (unlinked,None) out σ <->
    out = local_report c ∧ σ = (unlinked,None).
Proof.
  rewrite /unlink_local clear_after_finishes. split.
  - intros (mid & Hread & Hclear).
    apply read_local_finishes in Hread as [-> ->]. split; first done.
    by apply logical_clear_finishes in Hclear; rewrite detached_context in Hclear.
  - intros [-> ->]. exists (bound_after c,None). split; first by apply read_local_finishes.
    by apply logical_clear_finishes; rewrite detached_context.
Qed.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].

Definition local_observed {S} (project : S -> link_world) allowed c :=
  cleared_report project allowed (bound_result c) (bound_after c).
Lemma local_observed_exact {S} (project : S -> link_world) allowed c r u :
  local_observed project allowed c r u <->
    r = local_report c ∧ project u = unlinked ∧ allowed u.
Proof.
  unfold local_observed, cleared_report. split; intros [-> H];
    [rewrite detached_context in H|rewrite detached_context]; done.
Qed.

Theorem unlink_local_safe c :
  let job := unlink_local c in
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (unlinked,None)
    (scoped_exit catch_scope catch_heap [] report_output (report_slots local_fixed)
      (local_observed id (λ _,True) c)).
Proof.
  intro job.
  apply (scoped_completion_safe catch_scope catch_heap [] report_output (report_slots local_fixed)
    (local_observed id (λ _,True) c) job unlinked (local_fixed ++ bound_args c)
    resources catch_extra []).
  - apply catch_closed.
  - apply check_roots_exact. by destruct c; vm_compute.
  - by iIntros (γ) "$ _ _".
  - intros Hinv γ η δ. iIntros "Hargs Hw".
    iApply (clear_statement_wp id (λ _,True) (bound_result c) (bound_after c)
      γ η δ local_fixed (catch_extra γ) (read_local c) logical_clear).
    + apply local_instance.
    + by intros.
    + apply logical_clear_wp.
    + iApply (observe_statement_wp γ η δ catch_scope id (λ _,True) catch_heap
        (catch_extra γ) (catch_extra γ) catch_fields (Link ContextLink)
        context_job local_fixed (bound_args c) unlinked bound_program bound_action
        (bound_result c) (bound_after c) with "[] Hargs Hw").
      * intros r u H. by apply (bound_exact c) in H as [-> ->].
      * apply local_instance.
      * by intros.
      * apply context_live.
      * apply reads_context.
      * iApply (checked_handler_wp γ η δ bound_identity bound_names bound_source
          bound_code (bound_args c) unlinked bound_checked (bound_ready γ c)).
Qed.
