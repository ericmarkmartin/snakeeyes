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

Local Open Scope nat_scope.

Definition rebound_memory := ((link_world * list nat) * state)%type.
Definition rebound_interpreter := extended_api (Aux:=list nat) catch_api.
Definition rebound_managers b :=
  overlay_manager (V:=rebound_memory) erase service_fixed (rebound_config b).
Definition rebound_policy_at s :=
  overlay_policy (V:=rebound_memory) erase service_fixed (rebound_policy s).
Definition rebound_stack_c ptr syms (_ : handler_stack nat) :=
  generated_methods rebound_route catch_api rebound_bodies (reject_call 13) ptr syms log_hold.
Definition rebound_public := method_heap (Aux:=list nat) rebound_heap.
Definition rebound_resources {Σ : gFunctors} syms v : iProp Σ :=
  method_resources syms (λ (_ : link_world) (_ : option nat),emp%I) (v : rebound_memory) None.

Section Binding.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable suppress : bool.
  Local Notation p := (rebound_stack_c ptr syms).
  Local Notation m := (stack_semantics (p catch_scope)).
  Local Notation fail := (λ _ : handler_stack nat,reject_call (W:=link_world) 13).
  Definition rebound_effective (_ : handler_stack nat) :=
    replace_calls rebound_interpreter (call m).
  Definition rebound_context t := stack_context p t (rebound_managers suppress).
  Definition rebound_concrete :=
    try_effect rebound_effective rebound_context catch_table inactive_unavailable
      rebound_policy_at catch_scope rebound_names rebound_source.
  Definition rebound_generated :=
    catch_stack p catch_scope (rebound_managers suppress) id catch_table inactive_unavailable
      rebound_policy_at rebound_code.

  Lemma rebound_generated_runs v :
    job_effect (rebound_generated rebound_args) v None (rebound_concrete rebound_args v) local_pending.
  Proof.
    exact (generated_handler_runs rebound_route catch_api rebound_bodies fail
      ptr syms log_hold (rebound_config suppress) rebound_policy catch_scope catch_table
      rebound_names rebound_source rebound_code rebound_args rebound_checked v).
  Qed.

  Lemma rebound_projects :
    projects_answer erase (installed syms) (rebound_action suppress rebound_args)
      (rebound_concrete rebound_args).
  Proof.
    exact (generated_handler_projects rebound_route catch_api rebound_bodies fail
      ptr syms log_hold (rebound_config suppress) rebound_policy catch_scope catch_table
      rebound_names rebound_source rebound_code rebound_args rebound_unary
      (λ _ _,eq_refl) rebound_checked).
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state rebound_memory nat)}.
  Variable γ : object_names.
  Variables η δ : gname.
  Local Notation fixed := (list_roots γ (fixed_slots rebound_id catch_table)).
  Local Notation rt :=
    (managed_runtime γ η δ rebound_public (rebound_resources syms) catch_scope).
  Local Notation empty := (λ _ : link_world, (emp%I : iProp Σ)).

  Lemma rebound_generated_wp v :
    installed syms v ->
    ⊢ statement_spec rt (root γ) fixed δ rebound_concrete rebound_generated rebound_args v.
  Proof.
    intros Hv.
    refine (generated_handler_wp rebound_route catch_api rebound_bodies fail
      ptr syms log_hold (rebound_config suppress) rebound_policy catch_scope catch_table
      rebound_names rebound_source rebound_code rebound_args rebound_unary (λ _ _,eq_refl)
      rebound_checked γ η δ rebound_id rebound_heap empty (rebound_arguments suppress)
      eq_refl (rebound_direct suppress) _ (rebound_truth suppress) _ _ v Hv
      (rebound_ready γ suppress (erase v))).
    - intros which x u. by exists (linked_record 33 u.1).
    - intros e x. iApply reserved_control. intros u. by exists (linked_record 33 u.1).
    - intros t. iApply (generated_checked rebound_route catch_api rebound_bodies 13 ptr syms
        log_hold rebound_heap (λ w _,empty w) γ rebound_unary (λ _ _,eq_refl) δ).
      + intros u. by exists (linked_record 31 false).
      + by iIntros (u) "$".
      + apply rebound_frames.
  Qed.

  (* The same public handler proof applies to the compiled binding. *)
  Theorem rebound_public_wp w :
    ⊢ statement_spec (public_state erase (installed syms) rt) (root γ) fixed δ
      (rebound_action suppress) rebound_generated rebound_args w.
  Proof.
    apply (project_statement_wp erase (installed syms) _ rebound_concrete rt).
    - apply rebound_projects.
    - intros v Hv _. by apply rebound_generated_wp.
  Qed.
End Binding.
