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
  MixedWP ServiceCallbacks GetterHistory GeneratedHandler.
From SnakeEyes.Palladium Require Import StackProgram SavedGlobalModel ReboundProgram
  ReboundEffects ReboundTrace ReboundSafety.
From SnakeEyes.Palladium Require Import Lockstep HandlerAssets ScopedCompletion PhaseRuns
  StatementConclusion JobProjection.
From SnakeEyes.CAPI Require Import NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import ManagerBounds CompiledHistory
  ReboundBinding ReboundHistory MixedPrograms NestedSafety.

Local Open Scope nat_scope.
Local Notation fixed := (fixed_slots rebound_id catch_table).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state rebound_memory nat); handlersΣ nat].

Section Verification.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable suppress : bool.
  Variable log : list nat.
  Variable σ : state.
  Local Notation job := (rebound_generated ptr syms suppress rebound_args).
  Local Notation start := ((unlinked,log),σ).
  Local Notation trace := (rebound_history ptr syms suppress unlinked log).
  Local Notation obs := (observed_history (rebound_result suppress) unlinked (rebound_log suppress log)
    σ catch_scope rebound_heap [] fixed).
  Local Notation machine := (sequential_language (job_machine job)).

  Theorem rebound_generated_safe :
    linked syms σ -> adequate (Λ:=machine) NotStuck (job_start job) (start,None) obs.
  Proof.
    intros Hlink.
    apply (history_safe syms _ job _ _ _ _ _ _ trace σ Hlink).
    apply (statement_graph_safe catch_scope rebound_public [] fixed rebound_args
      (rebound_concrete ptr syms suppress) job start resources (λ _,rebound_resources syms) []).
    - apply rebound_closed.
    - apply check_roots_exact. by vm_compute.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ η δ.
      pose proof (rebound_generated_wp (Σ:=resources) ptr syms suppress γ η δ
        start Hlink) as Hwp.
      iIntros "Hf Hxs Hw". iApply (Hwp with "Hf Hxs Hw").
  Qed.

  (* No capacity premise is needed to project any completed run. *)
  Theorem rebound_project_run answer t err :
    linked syms σ ->
    job_finishes job (start,None) answer (t,err) ->
    job_finishes (rebound_job suppress) (unlinked,None) answer (erase t,err) ∧ installed syms t.
  Proof.
    intros Hlink. exact (project_completion erase (installed syms) (rebound_job suppress)
      job (rebound_action suppress rebound_args) (rebound_concrete ptr syms suppress rebound_args)
      local_pending start None (rebound_job_runs suppress unlinked)
      (rebound_generated_runs ptr syms suppress start) (rebound_projects ptr syms suppress)
      Hlink answer t err).
  Qed.

  (* Sufficient room for one Echo supplies the missing existence
     direction. The public final state includes all slots and the
     exception indicator. The private witness records each retain. *)
  Theorem rebound_compare :
    linked syms σ -> capacity σ 1 ->
    ∀ answer w err,
      job_finishes (rebound_job suppress) (unlinked,None) answer (w,err) <->
        ∃ t, job_finishes job (start,None) answer (t,err) ∧ erase t = w ∧ installed syms t ∧
          t.1.2 = rebound_log suppress log ∧ preserved σ t.2.
  Proof.
    intros Hlink Hroom. refine (compare_completions erase (installed syms)
      (rebound_job suppress) job (rebound_action suppress rebound_args)
      (rebound_concrete ptr syms suppress rebound_args) local_pending start None
      (rebound_job_runs suppress unlinked) (rebound_generated_runs ptr syms suppress start)
      (rebound_projects ptr syms suppress) Hlink
      (λ t, t.1.2 = rebound_log suppress log ∧ preserved σ t.2) _ _).
    - intros r u a z H1 H2. apply (rebound_exact suppress unlinked) in H1 as [-> ->].
      by apply (rebound_exact suppress unlinked) in H2 as [-> ->].
    - destruct (proj2 (trace σ Hlink) Hroom) as (τ & Hrun & Hp).
      by exists (rebound_result suppress),((unlinked,rebound_log suppress log),τ).
  Qed.
End Verification.

Theorem rebound_compiled_verified suppress :
  let job := rebound_generated handles symbols_here suppress rebound_args in
  let start := (((unlinked,[]),initial_c),None) in
  (∃ τ, job_finishes job start (rebound_result suppress)
    (((unlinked,rebound_log suppress []),τ),local_pending (rebound_result suppress)) ∧
    preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (rebound_result suppress) unlinked (rebound_log suppress [])
      initial_c catch_scope rebound_heap [] fixed).
Proof.
  split.
  - pose proof (rebound_compare handles symbols_here suppress [] initial_c methods_linked
      (empty_capacity 1 ltac:(by vm_compute))) as Hcompare.
    destruct (proj1 (Hcompare _ _ _) (proj1 (rebound_verified suppress)))
      as ([[w log] τ] & Hrun & Hw & _ & Hl & Hp).
    cbn [fst snd erase] in Hw,Hl. subst w log. by exists τ.
  - exact (rebound_generated_safe handles symbols_here suppress [] initial_c methods_linked).
Qed.
