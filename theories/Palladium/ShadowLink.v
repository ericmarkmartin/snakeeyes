From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager Interop CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  ExpressionOwnership ExpressionBoundary FrameTrace FrameExpression FrameOperations
  FrameArguments FrameResults FrameChecked FrameBody FrameControl Segment InlineExpression
  StackProgram ManagerStack ManagerAssets ManagerSimple ManagerMethodSafety
  SavedGlobalModel GetterHeap ManagerHeap ManagerMethod ManagerMethodTyping
  Phases PhaseWP StatementSlots Statements StatementRuns StatementTyping WithTailWP StatementLink
  StatementGraph StatementCheck StatementRaise StatementRaiseWP ShadowProgram.

Local Open Scope nat_scope.

Section Readiness.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable fails : bool.
  Theorem shadow_ready t key f xs w :
    shadow_dispatch f xs w = PythonFrame key ->
    stack_frame_ready (shadow_effective fails t) manager_bodies (shadow_calls fails t) γ
      manager_heap (manager_extra γ) key f xs w.
  Proof.
    intros Hselect. apply manager_python in Hselect. apply source_on_stack.
    destruct key; destruct Hselect as [-> Hargs].
    - subst xs. apply (entry_ready_with γ (shadow_effective fails t) _ w
        (entry_effect_with (shadow_reply fails) w)).
      apply check_roots_exact. by destruct w as [[]|],fails; vm_compute.
    - apply check_frame_sound; first by rewrite Hargs.
      apply check_roots_exact. by destruct w; vm_compute.
  Qed.
End Readiness.

Section Verified.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable fails : bool.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation extra := (λ u, manager_extra γ u None).
  Local Notation rt := (managed_runtime γ η δ manager_heap extra outer_scope).
  Local Notation fixed := (list_roots γ (fixed_slots 22 shadow_table)).
  Local Notation action := (evaluate_statement (shadow_effective fails)
    (shadow_models fails) shadow_table outer_scope shadow_names shadow_source).

  (* The installed Python and native entries are shared by any
     checked statement whose expressions use only loads and calls. *)
  Theorem link_shadow_statement_with s missing identity (names : list string) source code xs w :
    check_parameters shadow_table names (length xs) source = Some code ->
    statement_needs_with (shadow_effective fails) (shadow_models fails) shadow_table
      (λ t, statement_services (shadow_effective fails t) shadow_table γ manager_heap extra)
      missing s names source code xs w ->
    inactive_control γ manager_heap extra missing -∗
    list_roots γ (fixed_slots identity shadow_table) -∗ list_roots γ xs -∗ managed_runtime γ η δ manager_heap extra s w None -∗
    job_wp δ (statement_stack_with (shadow_stack fails) s (shadow_config fails)
      id shadow_table missing code xs)
      (statement_post (managed_runtime γ η δ manager_heap extra s) (root γ) (list_roots γ (fixed_slots identity shadow_table))
        (evaluate_statement_with (shadow_effective fails) (shadow_models fails)
          shadow_table missing s names source) xs w).
  Proof.
    iIntros (Hcheck Hneeds) "#Hinactive Hf Hxs Hw".
    iApply (link_direct_statement_with (shadow_stack fails) s (shadow_config fails)
      shadow_dispatch (shadow_api fails) (frame_participant (shadow_api fails) manager_bodies)
      (single_segment (shadow_api fails) manager_bodies) (λ t, callbacks (reject_call (scoped_error t)))
      shadow_table identity γ η δ manager_heap extra names source code xs w missing
      with "Hinactive [] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - done.
    - exact Hneeds.
    - intros t. apply (ready_exit_inputs ExitSuppresses).
    - done.
    - exact direct_special.
    - intros. by exists (global_plain []).
    - apply (simple_verdict ExitSuppresses).
    - iIntros "!>" (t). iApply (link_graph_stack shadow_dispatch (shadow_api fails) manager_bodies
        (scoped_error t) γ manager_heap (manager_extra γ) δ).
      + apply (manager_native ExitSuppresses).
      + intros u. rewrite /scoped_error. by case_bool_decide; exists (global_plain []).
      + by iIntros (u) "$".
      + apply shadow_ready.
  Qed.

  Theorem link_shadow_statement identity (names : list string) source code xs w :
    check_parameters shadow_table names (length xs) source = Some code ->
    statement_sites code = [] ->
    list_roots γ (fixed_slots identity shadow_table) -∗ list_roots γ xs -∗ rt w None -∗
    job_wp δ (statement_stack (shadow_stack fails) outer_scope (shadow_config fails)
      id shadow_table code xs)
      (statement_post rt (root γ) (list_roots γ (fixed_slots identity shadow_table))
        (evaluate_statement (shadow_effective fails) (shadow_models fails)
          shadow_table outer_scope names source) xs w).
  Proof.
    intros Hcheck Hsites.
    iApply (link_shadow_statement_with outer_scope inactive_unavailable identity
      names source code xs w Hcheck with "[]").
    - apply no_statement_services; last done.
      by apply parameters_valid in Hcheck as (_ & _ & Hcheck).
    - iApply no_inactive_control.
  Qed.

  Theorem shadow_link w :
    fixed -∗ list_roots γ shadow_args -∗ rt w None -∗ job_wp δ (shadow_job fails)
      (statement_post rt (root γ) fixed action shadow_args w).
  Proof.
    apply (link_shadow_statement 22 shadow_names shadow_source shadow_code shadow_args w
      checked_shadow shadow_sites).
  Qed.
End Verified.
