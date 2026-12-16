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
  MixedWP ServiceCallbacks GetterHistory CatchBindings CatchCallbacks.

Local Open Scope nat_scope.

Definition catch_public := method_heap (Aux:=list nat) catch_heap.

Section Contract.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation low := (catch_effective ptr syms).
  Local Notation p := (catch_stack_c ptr syms).
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Definition catch_resources (v : catch_memory) : iProp Σ :=
    catch_extra γ (erase v) ∗ ⌜installed syms v⌝.
  Local Notation rt := (managed_runtime γ η δ catch_public catch_resources catch_scope).
  Local Notation visible := (public_state erase (installed syms) rt).
  Section Checked.
  Variable identity : nat.
  Variable names : list string.
  Variable source : Catch.statement string.
  Variable code : Catch.code.
  Variable xs : list nat.
  Hypothesis checked : check_try catch_table names (length xs) source = Some code.
  Hypothesis ready :
    try_needs effective checked_context catch_table
      (λ t, statement_services (effective t) catch_table γ catch_heap (catch_extra γ))
      inactive_unavailable catch_model catch_scope names source code xs unlinked.
  Local Notation public := (try_effect effective checked_context catch_table
    inactive_unavailable catch_model catch_scope names source).
  Local Notation job := (catch_procedure ptr syms code).
  Local Notation action := (catch_effect ptr syms names source).
  Local Notation fixed := (list_roots γ (fixed_slots identity catch_table)).
  Local Notation services := (λ t, statement_services (low t) catch_table γ catch_public catch_resources).

  Lemma checked_services v :
    installed syms v -> erase v = unlinked ->
    try_needs low (catch_context ptr syms) catch_table services inactive_unavailable
      catch_policy_at catch_scope names source code xs v.
  Proof.
    intros Hv Hw.
    apply (generated_handler_ready route_guard catch_api no_frames
      (λ t, rejected_call (call_failure t)) ptr syms log_hold unused_managers catch_model
      catch_scope catch_table names source code xs catch_arity (λ _ _,eq_refl) checked
      γ catch_heap (catch_extra γ) v Hv).
    by rewrite Hw.
  Qed.

  Theorem checked_generated_wp v :
    installed syms v -> erase v = unlinked ->
    ⊢ statement_spec rt (root γ) fixed δ action job xs v.
  Proof.
    intros Hv Hw.
    refine (generated_handler_wp route_guard catch_api no_frames (λ t, rejected_call (call_failure t))
      ptr syms log_hold unused_managers catch_model catch_scope catch_table names source code xs
      catch_arity (λ _ _,eq_refl) checked γ η δ identity catch_heap (catch_extra γ)
      unused_exit_inputs eq_refl _ _ unused_verdict _ _ v Hv _).
    - by intros.
    - intros which x u. by exists (linked_record 33 u.1).
    - intros e x. iApply report_control.
    - intros s. iApply (generated_error_calls route_guard catch_api no_frames (call_failure s)
        ptr syms log_hold γ catch_heap (catch_extra γ) δ catch_arity (λ _ _,eq_refl) with "[]").
      + intros w. unfold call_failure. destruct (visible_handler s) as [e|].
        * by exists 17,(if Nat.eqb e 13 then mark_context FailedGuard w else w).
        * by exists 13,w.
      + by intros [].
      + iApply fallback_control.
    - by rewrite Hw.
  Qed.

  (* The caller sees exactly the abstract objects, context edits,
     local slots and exception indicator. Private C state stays hidden. *)
  Theorem checked_public_wp :
    ⊢ statement_spec visible (root γ) fixed δ public job xs unlinked.
  Proof.
    apply (project_statement_wp erase (installed syms) _ action rt).
    - by apply (catch_checked_projects ptr syms names source code).
    - apply checked_generated_wp.
  Qed.
  End Checked.

  Local Notation fixed := (list_roots γ (fixed_slots catch_identity catch_table)).
  Local Notation job := (catch_generated ptr syms).
  Local Notation action := (catch_concrete ptr syms).
  Local Notation services := (λ t, statement_services (low t) catch_table γ catch_public catch_resources).

  Lemma catch_program_services c v :
    installed syms v -> erase v = unlinked ->
    try_needs low (catch_context ptr syms) catch_table services inactive_unavailable
      catch_policy_at catch_scope catch_names catch_source catch_code (catch_args c) v.
  Proof.
    apply (checked_services catch_names catch_source catch_code (catch_args c)
      catch_checked (catch_ready γ c)).
  Qed.

  Theorem catch_generated_wp c v :
    installed syms v -> erase v = unlinked ->
    ⊢ statement_spec rt (root γ) fixed δ action job (catch_args c) v.
  Proof.
    apply (checked_generated_wp catch_identity catch_names catch_source catch_code
      (catch_args c) catch_checked (catch_ready γ c)).
  Qed.

  Theorem catch_public_wp c :
    ⊢ statement_spec visible (root γ) fixed δ catch_action job (catch_args c) unlinked.
  Proof.
    exact (checked_public_wp catch_identity catch_names catch_source catch_code
      (catch_args c) catch_checked (catch_ready γ c)).
  Qed.
End Contract.
