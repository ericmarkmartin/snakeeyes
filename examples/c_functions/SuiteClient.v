From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Interop
  NativeExamples NativeStack CallStack CallExecution Participants Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackFailure Expression
  ExpressionFrame ExpressionProduct FrameControl FrameSteps FrameProjection FrameProducts
  ManagerStack ManagerSimple ManagerAssets ManagerLink ManagerProjection ManagerSimulation
  Phases PhaseWP ManagerJobs ManagerControl PublicBinding Segment InlineExpression
  StatementSlots Statements StatementCheck StatementRuns WithTailRuns WithTailWP
  StatementTyping StatementLink StatementProjection StatementServices StatementGraph
  StatementRaise StatementRaiseWP CatchDecision CatchSource CatchTyping CatchStack
  CatchOverlay CatchProjection CatchServices CatchLink CatchHeap CatchHeapWP CatchProgram CatchReady.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedWP ServiceCallbacks GetterHistory CatchBindings CatchContract
  ManagerBounds CompiledHistory NestedHandler.
From SnakeEyes.Palladium Require Import Lockstep HandlerAssets ScopedCompletion PhaseRuns
  StatementConclusion StatementFinally NestedCatch NestedCatchWP NestedCatchStack SuiteSafety.
From SnakeEyes.CAPI Require Import NativeCapacity.

Local Open Scope nat_scope.
Definition compiled_resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state catch_memory nat); handlersΣ nat].

(* Reuse the checked source program and the proved public readiness.
   A trace is needed for the exact private log and a completion
   witness. Erasure of terminating runs only uses the lowering check. *)
Section Compiled.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable names : list string.
  Variable source : Suite.source string.
  Variable code : Suite.code.
  Variable xs : list nat.
  Hypothesis Hchecked : lower_suite catch_table names (length xs) source = Some code.
  Variable w : link_world.
  Variable log : list nat.
  Variable σ : state.
  Local Notation program := (generated_suite ptr syms code).
  Local Notation job := (program xs).
  Local Notation action := (generated_effect ptr syms names source).
  Local Notation start := ((w,log),σ).
  Local Notation machine := (sequential_language (job_machine job)).
  Local Notation runs := (generated_suite_runs ptr syms names source code xs Hchecked start).

  Theorem replay_suite out v pending :
    linked syms σ -> job_finishes job (start,None) out (v,pending) ->
    job_finishes (fixture_program code xs) (w,None) out (erase v,pending).
  Proof.
    intros Hlink Hrun. apply runs in Hrun as (t & Hstep & [= <- ->]).
    destruct (generated_suite_projects ptr syms names source code xs Hchecked
      start out v Hlink Hstep) as [Hactual _].
    apply (stack_suite_exact_at checked_stack catch_scope unused_managers catch_api
      (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
      (λ s, callbacks (rejected_call (call_failure s))) catch_table
      (λ _,route_guard) inactive_unavailable catch_model names source code xs w
      (frame_returns _ _) (λ _,eq_refl) Hchecked).
    by exists (erase v).
  Qed.

  Variable n : nat.
  Variable reply : local_result nat nat nat.
  Variable after : link_world.
  Variable final : list nat.
  Hypothesis trace : history syms (action xs) (w,log) n reply (after,final).

  Theorem witness_suite :
    linked syms σ -> capacity σ n ->
    ∃ τ, job_finishes job (start,None) reply (((after,final),τ),local_pending reply)
      ∧ preserved σ τ.
  Proof.
    intros Hlink. exact (history_finishes syms _ job _ _ _ _ _ _ trace σ Hlink runs).
  Qed.

  Variable identity : nat.
  Local Notation fixed := (fixed_slots identity catch_table).
  Local Notation obs := (observed_history reply after final σ catch_scope catch_heap [] fixed).

  Theorem verify_suite_history :
    Forall (live (catch_heap w)) (fixed ++ xs) ->
    (∀ γ, fixture_ready (Σ:=compiled_resources) γ names source code xs w) ->
    linked syms σ -> adequate (Λ:=machine) NotStuck (job_start job) (start,None) obs.
  Proof.
    intros Hlive Hready Hlink.
    apply (history_safe syms _ job _ _ _ _ _ _ trace σ Hlink).
    apply (statement_graph_safe catch_scope catch_public [] fixed xs
      action job start compiled_resources (catch_resources syms) []).
    - apply catch_closed.
    - change (Forall (live (catch_heap w)) ((fixed ++ xs) ++ [])).
      by rewrite app_nil_r.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ.
      pose proof (generated_suite_wp (Σ:=compiled_resources) ptr syms names source code xs
        Hchecked γ η δ identity start Hlink (Hready γ)) as Hwp.
      iIntros "Hf Hxs Hw". iApply (Hwp with "Hf Hxs Hw").
  Qed.
End Compiled.
