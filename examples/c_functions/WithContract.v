From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop NativeExamples
  CallStack CallExecution Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame FrameSteps
  FrameProjection FrameProducts StackProgram BlockControl Normalize SortCheck InvocationContracts
  GetterHeap SavedGlobalModel ManagerStack ManagerSimple ManagerAssets ManagerLink
  ManagerProjection ManagerSimulation ManagerHeap ManagerMethod ManagerMethodTyping
  ManagerMethodSafety Phases PhaseWP ManagerJobs ManagerControl PublicBinding InlineExpression
  WithSource WithCheck WithProgram WithExamples WithEffects WithTyping WithLink WithWP
  WithClient WithProjection.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedWP NormalizedCallbacks ServiceCallbacks GetterHistory ManagerCallbacks WithBindings.

Local Open Scope nat_scope.

Section Client.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation api := compiled_operand_api.
  Local Notation actual := (compiled_operand ptr syms c).
  Local Notation model := (compiled_context ptr syms c).
  Local Notation job := (compiled_statement ptr syms c).
  Local Notation action := (compiled_evaluation ptr syms c).
  Local Notation pure := (managed_api c outer_scope).

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state manager_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation extra := (λ v, method_resources (Aux:=list nat) syms (manager_extra γ) v None).
  Local Notation rt := (managed_runtime γ η δ manager_public extra outer_scope).
  Local Notation visible := (public_state erase (installed syms) rt).
  Local Notation locals form := (list_roots γ (timed_roots form)).

  Lemma statement_services form v :
    installed syms v -> with_services actual model (timed_source form)
      timed_inputs (timed_code form) γ manager_public extra v.
  Proof.
    intros Hv.
    apply (project_with_services erase (installed syms) unchanged pure actual
      (statement_projection ptr syms c) (timed_model c) model
      (timed_source form) timed_inputs (timed_code form)
      (emitted_header form) (statement_entry ptr syms c)
      γ manager_heap (λ u, manager_extra γ u None) (λ t, ⌜installed syms t⌝%I) v).
    - by intros a b _ Hb _; iIntros "_"; iModIntro.
    - done.
    - apply timed_requirements. intros _ held. apply (entry_support γ c outer_scope).
  Qed.

  Theorem statement_link form v :
    installed syms v ->
    locals form -∗ rt v None -∗ job_wp δ (job form)
      (with_post rt (root γ) (locals form) (action form) v).
  Proof.
    intros Hv. iIntros "Hl Hw".
    iApply (link_with_direct p outer_scope (compiled_config c)
      (method_select (Aux:=list nat) (manager_dispatch c)) api
      (block_participant api manager_blocks) (block_segment api manager_blocks None)
      (methods ptr syms log_hold (extended_fallback (Aux:=list nat)
        (reject_call (W:=access_state) (scoped_error outer_scope))))
      (timed_source form) timed_inputs (timed_code form)
      γ η δ manager_public extra v with "[] Hl Hw").
    - apply block_returns.
    - done.
    - apply checked_header.
    - by apply statement_services.
    - intros u r. exact (ready_exit_inputs c (erase u) r).
    - done.
    - apply overlay_direct. exact direct_special.
    - intros which x u. by exists (global_plain []).
    - apply (overlay_verdict erase service_fixed _ manager_heap).
      + by intros.
      + intros [[u l] σ] [[w k] τ] [Hl Hσ] Hw.
        cbn [fst snd erase] in *. by subst.
      + apply simple_verdict.
    - iIntros "!>" (t). iApply (compiled_manager_link ptr syms c γ δ t).
  Qed.

  (* A caller can use the checked statement's own public effect
     and loaned locals. Native history stays in the binding. *)
  Theorem statement_contract form w :
    locals form -∗ visible w None -∗ job_wp δ (job form)
      (with_post visible (root γ) (locals form) (timed_action c form) w).
  Proof.
    apply (project_with_wp erase (installed syms) _ (action form) rt).
    - apply statement_refines.
    - apply statement_link.
  Qed.
End Client.
