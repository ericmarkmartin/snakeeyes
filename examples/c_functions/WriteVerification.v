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
  ManagerBounds CompiledHistory NestedHandler SuiteClient WriteHistory MixedPrograms NestedSafety.
From SnakeEyes.Palladium Require Import Lockstep HandlerAssets ScopedCompletion PhaseRuns
  StatementConclusion StatementFinally NestedCatch NestedCatchWP NestedCatchStack SuiteSafety
  AssignProgram AssignSafety.
From SnakeEyes.CAPI Require Import NativeCapacity.

Local Open Scope nat_scope.
Local Notation fixed := (fixed_slots write_identity catch_table).

Section Run.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : write_case.
  Local Notation args := (write_args c).
  Local Notation program := (generated_suite ptr syms write_code).
  Local Notation job := (program args).

  Theorem write_generated_wp `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
      !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)} γ η δ :
    let rt := managed_runtime γ η δ catch_public (catch_resources syms γ) catch_scope in
    ⊢ statement_spec (public_state erase (installed syms) rt) (root γ) (list_roots γ fixed)
      δ write_action program args unlinked.
  Proof.
    exact (generated_public_suite ptr syms write_names write_source write_code args write_checked
      γ η δ write_identity unlinked (write_ready γ c)).
  Qed.

  Variable log : list nat.
  Variable σ : state.
  Local Notation start := ((unlinked,log),σ).

  Theorem write_generated_exit ys r v pending :
    linked syms σ -> job_finishes job (start,None) (ys,r) (v,pending) ->
    ys = <[6:=transformed c]> args ∧ ys !! 6 = Some (transformed c) ∧
    match r with
    | Returned x => pending = None ∧ x = transformed c
    | Raised e => pending = Some 17 ∧ e = 17 ∧ context_of (erase v) e = Some 13
    end.
  Proof.
    intros Hlink Hrun. apply write_commit.
    exact (replay_suite ptr syms write_names write_source write_code args write_checked
      unlinked log σ (ys,r) v pending Hlink Hrun).
  Qed.

  Theorem write_generated_safe :
    linked syms σ ->
    adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (start,None)
      (observed_history (write_result c) (write_after c) (write_log c log)
        σ catch_scope catch_heap [] fixed).
  Proof.
    refine (verify_suite_history ptr syms write_names write_source write_code args write_checked
      unlinked log σ _ _ _ _ (write_history ptr syms c log)
      write_identity _ (λ γ,write_ready γ c)).
    apply check_roots_exact. by destruct c as [[] [] []]; vm_compute.
  Qed.
End Run.

Theorem write_compiled_verified c :
  let job := generated_suite handles symbols_here write_code (write_args c) in
  let start := (((unlinked,[]),initial_c),None) in
  (∃ τ, job_finishes job start (write_result c)
    (((write_after c,write_log c []),τ),local_pending (write_result c)) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (write_result c) (write_after c) (write_log c [])
      initial_c catch_scope catch_heap [] fixed).
Proof.
  split.
  - apply (witness_suite handles symbols_here write_names write_source write_code (write_args c)
      write_checked unlinked [] initial_c _ _ _ _ (write_history handles symbols_here c [])
      methods_linked).
    exact (empty_capacity 1 ltac:(by vm_compute)).
  - exact (write_generated_safe handles symbols_here c [] initial_c methods_linked).
Qed.
