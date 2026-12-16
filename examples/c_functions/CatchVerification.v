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
  ManagerBounds CompiledHistory CatchRetains MixedPrograms NestedSafety.
From SnakeEyes.Palladium Require Import Lockstep HandlerAssets ScopedCompletion
  PhaseRuns StatementConclusion CatchResult.
From SnakeEyes.CAPI Require Import NativeCapacity.

Local Open Scope nat_scope.
Local Notation fixed := (fixed_slots catch_identity catch_table).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state catch_memory nat); handlersΣ nat].

(* The checked handler, its pure readiness and its native history
   suffice for safety. The caller supplies the actual identity of
   its own code object and the initial checked locals. *)
Theorem checked_history_safe ptr syms identity names source code xs log n reply world final σ :
  check_try catch_table names (length xs) source = Some code ->
  Forall (live (catch_heap unlinked)) (fixed_slots identity catch_table ++ xs) ->
  (∀ γ, try_needs effective checked_context catch_table
    (λ t, statement_services (Σ:=resources) (effective t) catch_table γ catch_heap (catch_extra γ))
    inactive_unavailable catch_model catch_scope names source code xs unlinked) ->
  history syms (catch_effect ptr syms names source xs) (unlinked,log) n reply (world,final) ->
  linked syms σ ->
  let job := catch_procedure ptr syms code xs in
  adequate (Λ:=sequential_language (job_machine job)) NotStuck
    (job_start job) (((unlinked,log),σ),None)
    (observed_history reply world final σ catch_scope catch_heap []
      (fixed_slots identity catch_table)).
Proof.
  intros Hcheck Hlive Hready Htrace Hlink job.
  apply (history_safe syms _ job _ _ _ _ _ _ Htrace σ Hlink).
  apply (statement_graph_safe catch_scope catch_public [] (fixed_slots identity catch_table) xs
    (catch_effect ptr syms names source) job ((unlinked,log),σ) resources (catch_resources syms) []).
  - apply catch_closed.
  - change (Forall (live (catch_heap unlinked)) ((fixed_slots identity catch_table ++ xs) ++ [])).
    by rewrite app_nil_r.
  - by iIntros (γ) "H _ _"; iFrame.
  - intros Hinv γ η δ.
    pose proof (checked_generated_wp (Σ:=resources) ptr syms γ η δ identity names source code xs
      Hcheck (Hready γ) ((unlinked,log),σ) Hlink eq_refl) as Hwp.
    iIntros "Hf Hxs Hw". iApply (Hwp with "Hf Hxs Hw").
Qed.

Section Safety.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : catch_case.
  Variable log : list nat.
  Variable σ : state.
  Local Notation job := (catch_generated ptr syms (catch_args c)).
  Local Notation action := (catch_concrete ptr syms).
  Local Notation start := ((unlinked,log),σ).
  Local Notation obs := (observed_history (catch_result c) (catch_after c) (catch_log c log)
    σ catch_scope catch_heap [] fixed).
  Local Notation machine := (sequential_language (job_machine job)).

  Theorem catch_generated_safe :
    linked syms σ -> adequate (Λ:=machine) NotStuck (job_start job) (start,None) obs.
  Proof.
    intros Hlink.
    refine (checked_history_safe ptr syms catch_identity catch_names catch_source catch_code
      (catch_args c) log _ _ _ _ σ catch_checked _ (λ γ,catch_ready γ c)
      (catch_history ptr syms c log) Hlink).
    apply check_roots_exact. by destruct c; vm_compute.
  Qed.

  Theorem catch_generated_witness :
    linked syms σ -> capacity σ (catch_space c) ->
    ∃ τ, job_finishes job (start,None) (catch_result c)
      (((catch_after c,catch_log c log),τ),local_pending (catch_result c)) ∧ preserved σ τ.
  Proof.
    intros Hlink. exact (history_finishes syms _ job _ _ _ _ _ _ (catch_history ptr syms c log)
      σ Hlink (catch_generated_runs ptr syms c start)).
  Qed.

  (* When the original error survives, the graph stays unchanged. On
     replacement, the context edge goes to the exact handled object. *)
  Theorem catch_generated_error ys e u log' τ pending :
    linked syms σ ->
    job_finishes job (start,None) (ys,Raised e) (((u,log'),τ),pending) ->
    pending = Some e ∧ log' = catch_log c log ∧ preserved σ τ ∧
      (e = 13 ∧ u = unlinked ∨ e ≠ 13 ∧ context_of u e = Some 13).
  Proof.
    intros Hlink H. apply (catch_generated_runs ptr syms c start) in H as (v & Hrun & [= <- ->]).
    destruct (proj1 (catch_history ptr syms c log σ Hlink) _ _ _ Hrun)
      as [[= _ He] [[= -> ->] Hp]].
    do 3 (split; first done). by apply (escaping_context c).
  Qed.
End Safety.

(* Use the same concrete pointer map and method table as the other
   Echo clients. One pair of argument temporaries suffices for all
   eight cases, including a second guard followed by another call. *)
Theorem catch_compiled_verified c :
  let job := catch_generated handles symbols_here (catch_args c) in
  let start := (((unlinked,[]),initial_c),None) in
  (∃ τ, job_finishes job start (catch_result c)
    (((catch_after c,catch_log c []),τ),local_pending (catch_result c)) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (catch_result c) (catch_after c) (catch_log c [])
      initial_c catch_scope catch_heap [] fixed).
Proof.
  split.
  - apply (catch_generated_witness handles symbols_here c [] initial_c methods_linked).
    exact (capacity_down _ _ _ (catch_space_limit c) (empty_capacity 1 ltac:(by vm_compute))).
  - exact (catch_generated_safe handles symbols_here c [] initial_c methods_linked).
Qed.
