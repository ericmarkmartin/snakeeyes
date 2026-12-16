From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackFailure Expression ExpressionFrame
  FrameControl Segment InlineExpression ManagerStack ManagerAssets ManagerSimple
  SavedGlobalModel SortServices Phases PhaseWP StatementSlots WithTailWP StatementRuns
  StatementRaise StatementRaiseWP StatementLink CatchSource CatchDecision CatchStack CatchTyping
  CatchLink CatchHeap CatchHeapWP CatchProgram CatchResult DirectManagers.

From SnakeEyes.Palladium Require Import Lockstep PhaseRuns WithTailRuns StatementConclusion StatementGraph
  StatementFinally CatchReady CatchGuards NestedCatch NestedCatchRuns NestedCatchWP
  NestedCatchStack NestedCatchProgram NestedCatchTrace NestedCatchSafety StatementTrace.

Local Open Scope nat_scope.

(* This fixture runs checked suites with the same two-level exception
   heap and callable registry used for the ordered catch examples.
   It also exposes the exact exits separately from all-run safety. *)
Definition fixture_action :=
  suite_effect (Name:=string) effective checked_context catch_table
    inactive_unavailable catch_model catch_scope.
Definition fixture_program :=
  suite_stack checked_stack catch_scope unused_managers id catch_table
    inactive_unavailable catch_model.
Definition fixture_resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].
Definition fixture_ready `{!objectsG Σ nat} γ :=
  suite_needs (Name:=string) effective checked_context catch_table
    (λ t, statement_services (Σ:=Σ) (effective t) catch_table γ catch_heap (catch_extra γ))
    inactive_unavailable catch_model catch_scope.

Section Example.
  Variable names : list string.
  Variable source : Suite.source string.
  Variable code : Suite.code.
  Variable xs : list nat.
  Variable w : link_world.
  Variable reply : local_result nat nat nat.
  Variable after : link_world.
  Hypothesis Hchecked : lower_suite catch_table names (length xs) source = Some code.
  Hypothesis Htrace : transition_at (fixture_action names source xs) w reply after.
  Local Notation job := (fixture_program code xs).
  Local Notation machine := (sequential_language (job_machine job)).

  Theorem fixture_finishes out σ :
    job_finishes job (w,None) out σ <-> out = reply ∧ σ = (after,local_pending out).
  Proof.
    apply (statement_conclusion _ _ _ _ _ Htrace).
    apply (stack_suite_exact_at checked_stack catch_scope unused_managers catch_api
      (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
      (λ s, callbacks (rejected_call (call_failure s))) catch_table
      (λ _,route_guard) inactive_unavailable catch_model names source code xs w
      (frame_returns _ _) (λ _,eq_refl) Hchecked).
  Qed.

  Variable identity : nat.
  Local Notation fixed := (fixed_slots identity catch_table).

  Theorem fixture_safe :
    Forall (live (catch_heap w)) (fixed ++ xs) ->
    (∀ γ, fixture_ready (Σ:=fixture_resources) γ names source code xs w) ->
    adequate (Λ:=machine) NotStuck (job_start job) (w,None)
      (statement_observation catch_scope catch_heap [] fixed reply after).
  Proof.
    intros Hlive Hready. apply (statement_safe_result _ _ _ _ _ _ _ _ _ Htrace).
    apply (statement_graph_safe catch_scope catch_heap [] fixed xs (fixture_action names source)
      job w fixture_resources catch_extra []).
    - apply catch_closed.
    - by rewrite app_nil_r.
    - by iIntros (γ) "$ _ _".
    - intros Hinv γ η δ. exact (checked_suite_wp γ η δ identity names source code xs w
        Hchecked (Hready γ)).
  Qed.
End Example.
