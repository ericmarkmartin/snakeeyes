From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  Segment FrameControl InlineExpression ScopedCompletion StackFailure StatementSlots
  StatementGraph StatementLink StatementConclusion StatementRaise WithTailRuns
  CatchStack CatchHeap CatchHeapWP CatchProgram CatchResult CatchReady.

Local Open Scope nat_scope.
Local Notation job c := (catch_job (catch_args c)).
Local Notation machine c := (sequential_language (job_machine (job c))).
Local Notation fixed := (fixed_slots catch_identity catch_table).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].

Definition catch_observation c :=
  statement_observation catch_scope catch_heap [] fixed (catch_result c) (catch_after c).

Theorem catch_finishes c out σ :
  job_finishes (job c) (unlinked,None) out σ <->
    out = catch_result c ∧ σ = (catch_after c,local_pending out).
Proof.
  apply (statement_conclusion _ _ _ _ _ (catch_exact c)).
  apply (stack_try_exact checked_stack catch_scope unused_managers route_guard catch_api
    (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
    (λ s, callbacks (rejected_call (call_failure s))) catch_table inactive_unavailable
    catch_model catch_names catch_source catch_code (catch_args c) unlinked
    (frame_returns _ _) (λ _, eq_refl) catch_checked).
Qed.

(* The source outcome is attained. All executions of the lowered
   job are safe, with the same final world and live caller slots. *)
Theorem catch_verified c :
  job_finishes (job c) (unlinked,None) (catch_result c)
    (catch_after c,local_pending (catch_result c)) ∧
  adequate (Λ:=machine c) NotStuck (job_start (job c)) (unlinked,None) (catch_observation c).
Proof.
  split; first by apply catch_finishes.
  apply (statement_safe_result _ _ _ _ _ _ _ _ _ (catch_exact c)).
  apply (statement_graph_safe catch_scope catch_heap [] fixed (catch_args c)
    catch_action (job c) unlinked resources catch_extra []).
  - apply catch_closed.
  - apply check_roots_exact. by destruct c; vm_compute.
  - by iIntros (γ) "$ _ _".
  - intros Hinv γ η δ. apply checked_catch_wp.
Qed.

(* Check the context edge in the actual graph selected by a
   completed job, including the case where the guard itself raises. *)
Corollary catch_raised c xs e w pending :
  job_finishes (job c) (unlinked,None) (xs,Raised e) (w,pending) ->
  pending = Some e ∧ (e = 13 ∧ w = unlinked ∨ e ≠ 13 ∧ context_of w e = Some 13).
Proof.
  intros H. apply catch_finishes in H as [[= _ He] [= -> ->]].
  split; first done. by apply escaping_context.
Qed.
