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
  ManagerBounds CompiledHistory CatchVerification CatchLocalHistory MixedPrograms NestedSafety.
From SnakeEyes.Palladium Require Import Lockstep HandlerAssets ScopedCompletion PhaseRuns
  StatementConclusion CatchLocal CatchLocalTrace CatchLocalSafety.
From SnakeEyes.CAPI Require Import NativeCapacity.

Local Open Scope nat_scope.
Local Notation fixed := (fixed_slots bound_identity catch_table).

Section Client.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation program := (catch_procedure ptr syms bound_code).

  (* A caller keeps exactly the same public contract for the Python
     statement while the body of Echo is now generated C. *)
  Lemma bound_generated_wp `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
      !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)} γ η δ c :
    let rt := managed_runtime γ η δ catch_public (catch_resources syms γ) catch_scope in
    ⊢ statement_spec (public_state erase (installed syms) rt) (root γ) (list_roots γ fixed)
      δ bound_action program (bound_args c) unlinked.
  Proof.
    exact (checked_public_wp ptr syms γ η δ bound_identity bound_names bound_source
      bound_code (bound_args c) bound_checked (bound_ready γ c)).
  Qed.

  Variable c : bound_case.
  Variable log : list nat.
  Variable σ : state.
  Local Notation job := (program (bound_args c)).
  Local Notation start := ((unlinked,log),σ).
  Local Notation obs := (observed_history (bound_result c) (bound_after c) (bound_log c log)
    σ catch_scope catch_heap [] fixed).
  Local Notation machine := (sequential_language (job_machine job)).

  Theorem bound_generated_safe :
    linked syms σ -> adequate (Λ:=machine) NotStuck (job_start job) (start,None) obs.
  Proof.
    intros Hlink.
    refine (checked_history_safe ptr syms bound_identity bound_names bound_source bound_code
      (bound_args c) log _ _ _ _ σ bound_checked _ (λ γ,bound_ready γ c)
      (bound_history ptr syms c log) Hlink).
    apply check_roots_exact. by destruct c; vm_compute.
  Qed.

  Theorem bound_generated_witness :
    linked syms σ -> capacity σ 1 ->
    ∃ τ, job_finishes job (start,None) (bound_result c)
      (((bound_after c,bound_log c log),τ),local_pending (bound_result c)) ∧ preserved σ τ.
  Proof.
    intros Hlink. exact (history_finishes syms _ job _ _ _ _ _ _ (bound_history ptr syms c log)
      σ Hlink (catch_checked_runs ptr syms bound_names bound_source bound_code
        (bound_args c) start bound_checked)).
  Qed.

  Theorem bound_generated_exit ys r z :
    linked syms σ ->
    job_finishes job (start,None) (ys,r) z ->
    ys = bound_args c ∧ 13 ∉ ys ∧ r = bound_answer c ∧ z.2 = local_pending (ys,r).
  Proof.
    intros Hlink Hrun.
    apply (catch_checked_runs ptr syms bound_names bound_source bound_code (bound_args c)
      start bound_checked) in Hrun as ([w τ] & Hstep & ->).
    destruct (proj1 (bound_history ptr syms c log σ Hlink) _ _ _ Hstep) as [[= -> ->] _].
    split; first done. split; first apply no_input_exception. by split.
  Qed.
End Client.

Theorem bound_compiled_verified c :
  let job := catch_procedure handles symbols_here bound_code (bound_args c) in
  let start := (((unlinked,[]),initial_c),None) in
  (∃ τ, job_finishes job start (bound_result c)
    (((bound_after c,bound_log c []),τ),local_pending (bound_result c)) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (bound_result c) (bound_after c) (bound_log c [])
      initial_c catch_scope catch_heap [] fixed).
Proof.
  split.
  - apply (bound_generated_witness handles symbols_here c [] initial_c methods_linked).
    exact (empty_capacity 1 ltac:(by vm_compute)).
  - exact (bound_generated_safe handles symbols_here c [] initial_c methods_linked).
Qed.
