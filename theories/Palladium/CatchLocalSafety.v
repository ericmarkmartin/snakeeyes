From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Expression ExpressionFrame FrameControl
  StackFailure Segment InlineExpression Phases PhaseRuns StatementSlots WithTailRuns StatementLink
  StatementGraph StatementConclusion StatementRaise SortServices CatchSource CatchStack
  CatchTyping CatchHeap CatchHeapWP CatchProgram CatchReady CatchLocal CatchLocalTrace.

Local Open Scope nat_scope.

Section Readiness.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation services :=
    (λ s, statement_services (effective s) catch_table γ catch_heap (catch_extra γ)).

  Lemma bound_ready c :
    try_needs effective checked_context catch_table services inactive_unavailable
      catch_model catch_scope bound_names bound_source bound_code (bound_args c) unlinked.
  Proof.
    split; first by apply no_services.
    intros ys e u Hrun. apply (call_protected c) in Hrun as [[= -> [= ->]] ->].
    split; first by apply no_services.
    split; first by intros; apply guard_ready.
    split.
    - intros v _. split; [by apply no_services|by intros; apply no_services].
    - intros v _. split; first by apply no_services.
      split; first by intros; apply guard_ready.
      split; last done. intros t _. split.
      + by apply (raise_active _ _ _ 13).
      + by intros; apply no_services.
  Qed.
End Readiness.

Local Notation job c := (bound_program (bound_args c)).
Local Notation fixed := (fixed_slots bound_identity catch_table).
Local Notation machine c := (sequential_language (job_machine (job c))).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].
Definition bound_observation c :=
  statement_observation catch_scope catch_heap [] fixed (bound_result c) (bound_after c).

Theorem bound_finishes c out σ :
  job_finishes (job c) (unlinked,None) out σ <->
    out = bound_result c ∧ σ = (bound_after c,local_pending out).
Proof.
  apply (statement_conclusion _ _ _ _ _ (bound_exact c)).
  apply (stack_try_exact checked_stack catch_scope unused_managers route_guard catch_api
    (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
    (λ s, callbacks (rejected_call (call_failure s))) catch_table inactive_unavailable
    catch_model bound_names bound_source bound_code (bound_args c) unlinked
    (frame_returns _ _) (λ _,eq_refl) bound_checked).
Qed.

Theorem bound_verified c :
  job_finishes (job c) (unlinked,None) (bound_result c)
    (bound_after c,local_pending (bound_result c)) ∧
  adequate (Λ:=machine c) NotStuck (job_start (job c)) (unlinked,None) (bound_observation c).
Proof.
  split; first by apply bound_finishes.
  apply (statement_safe_result _ _ _ _ _ _ _ _ _ (bound_exact c)).
  apply (statement_graph_safe catch_scope catch_heap [] fixed (bound_args c)
    bound_action (job c) unlinked resources catch_extra []).
  - apply catch_closed.
  - apply check_roots_exact. by destruct c; vm_compute.
  - by iIntros (γ) "$ _ _".
  - intros Hinv γ η δ. exact (checked_handler_wp γ η δ bound_identity bound_names bound_source
      bound_code (bound_args c) unlinked bound_checked (bound_ready γ c)).
Qed.

(* Neither a returned reference to 13 nor a pending reference to
   that same object is an ordinary local after the clause ends. *)
Corollary target_cleared c ys out w pending :
  job_finishes (job c) (unlinked,None) (ys,out) (w,pending) ->
  ys = bound_args c ∧ 13 ∉ ys ∧
    match out with
    | Returned x => x = 13 ∧ pending = None
    | Raised e => pending = Some e ∧ (e = 13 ∨ context_of w e = Some 13)
    end.
Proof.
  intros H. apply bound_finishes in H as [[= -> ->] [= -> ->]].
  split; first done. split; first apply no_input_exception.
  destruct c; split; try done; first [by left|by right].
Qed.
