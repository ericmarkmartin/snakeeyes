From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Interop
  NativeExamples CallStack CallExecution Participants Attributes ContextManager ExceptionStack.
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
  ManagerBounds CompiledHistory NestedHandler LayeredHistory MixedPrograms NestedSafety.
From SnakeEyes.Palladium Require Import Lockstep HandlerAssets ScopedCompletion PhaseRuns
  StatementConclusion StatementFinally NestedCatch NestedCatchWP NestedCatchProgram NestedCatchTrace NestedCatchSafety.
From SnakeEyes.CAPI Require Import NativeCapacity.

Local Open Scope nat_scope.
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state catch_memory nat); handlersΣ nat].
Local Notation fixed mode := (fixed_slots (layered_identity mode) catch_table).

Section Client.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable mode : cleanup_mode.
  Variable kind : inner_pattern.
  Local Notation program := (generated_suite ptr syms (layered_code mode)).
  Local Notation action := (generated_effect ptr syms layered_names (layered_source mode)).

  Lemma layered_public_wp `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
      !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)} γ η δ :
    let rt := managed_runtime γ η δ catch_public (catch_resources syms γ) catch_scope in
    ⊢ statement_spec (public_state erase (installed syms) rt) (root γ)
      (list_roots γ (fixed mode)) δ (layered_action mode) program (layered_args kind) unlinked.
  Proof.
    exact (generated_public_suite ptr syms layered_names (layered_source mode)
      (layered_code mode) (layered_args kind) (layered_checked mode)
      γ η δ (layered_identity mode) unlinked (layered_ready γ mode kind)).
  Qed.

  Variable log : list nat.
  Variable σ : state.
  Local Notation job := (program (layered_args kind)).
  Local Notation start := ((unlinked,log),σ).
  Local Notation obs := (observed_history (layered_result mode kind) layered_after
    (layered_log mode kind log) σ catch_scope catch_heap [] (fixed mode)).
  Local Notation machine := (sequential_language (job_machine job)).
  Local Notation trace := (layered_history ptr syms mode kind log).
  Local Notation runs := (generated_suite_runs ptr syms layered_names (layered_source mode)
    (layered_code mode) (layered_args kind) (layered_checked mode) start).

  Theorem layered_generated_safe :
    linked syms σ -> adequate (Λ:=machine) NotStuck (job_start job) (start,None) obs.
  Proof.
    intros Hlink.
    apply (history_safe syms _ job _ _ _ _ _ _ trace σ Hlink).
    apply (statement_graph_safe catch_scope catch_public [] (fixed mode) (layered_args kind)
      action job start resources (catch_resources syms) []).
    - apply catch_closed.
    - change (Forall (live (catch_heap unlinked)) (((fixed mode) ++ layered_args kind) ++ [])).
      by destruct mode,kind; apply check_roots_exact; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ.
      pose proof (generated_suite_wp (Σ:=resources) ptr syms layered_names (layered_source mode)
        (layered_code mode) (layered_args kind) (layered_checked mode) γ η δ (layered_identity mode) start Hlink
        (layered_ready γ mode kind)) as Hwp.
      iIntros "Hf Hxs Hw". iApply (Hwp with "Hf Hxs Hw").
  Qed.

  Theorem layered_generated_witness :
    linked syms σ -> capacity σ 1 ->
    ∃ τ, job_finishes job (start,None) (layered_result mode kind)
      (((layered_after,layered_log mode kind log),τ),local_pending (layered_result mode kind))
      ∧ preserved σ τ.
  Proof.
    intros Hlink. exact (history_finishes syms _ job _ _ _ _ _ _ trace σ Hlink runs).
  Qed.

  (* Erase the private memory and retention log. Every concrete
     completion is also a completion of the independent abstract job,
     with the same locals, return identity and pending indicator. *)
  Theorem layered_projected_exit out v pending :
    linked syms σ -> job_finishes job (start,None) out (v,pending) ->
    job_finishes (layered_program mode (layered_args kind))
      (unlinked,None) out (erase v,pending).
  Proof.
    intros Hlink Hrun. apply runs in Hrun as (t & Hstep & [= <- ->]).
    destruct (generated_suite_projects ptr syms layered_names (layered_source mode)
      (layered_code mode) (layered_args kind) (layered_checked mode)
      start out v Hlink Hstep) as [Hactual _].
    apply (layered_exact mode kind) in Hactual as [-> ->]. by apply layered_finishes.
  Qed.
End Client.

Theorem layered_compiled_verified mode kind :
  let job := generated_suite handles symbols_here (layered_code mode) (layered_args kind) in
  let start := (((unlinked,[]),initial_c),None) in
  (∃ τ, job_finishes job start (layered_result mode kind)
    (((layered_after,layered_log mode kind []),τ),local_pending (layered_result mode kind))
    ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (layered_result mode kind) layered_after (layered_log mode kind [])
      initial_c catch_scope catch_heap [] (fixed mode)).
Proof.
  split.
  - apply (layered_generated_witness handles symbols_here mode kind [] initial_c methods_linked).
    exact (empty_capacity 1 ltac:(by vm_compute)).
  - exact (layered_generated_safe handles symbols_here mode kind [] initial_c methods_linked).
Qed.
