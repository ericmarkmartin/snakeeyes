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
  StatementGraph ShadowProgram.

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
  Local Notation action := (evaluate_statement (shadow_effective fails outer_scope)
    (shadow_model fails) shadow_table shadow_names shadow_source).

  Theorem shadow_link w :
    fixed -∗ list_roots γ shadow_args -∗ rt w None -∗ job_wp δ (shadow_job fails)
      (statement_post rt (root γ) fixed action shadow_args w).
  Proof.
    iIntros "Hf Hxs Hw".
    iApply (link_direct_statement (shadow_stack fails) outer_scope (shadow_config fails)
      shadow_dispatch (shadow_api fails) (frame_participant (shadow_api fails) manager_bodies)
      (single_segment (shadow_api fails) manager_bodies) (callbacks (reject_call (scoped_error outer_scope)))
      shadow_table 22 γ η δ manager_heap extra shadow_names shadow_source shadow_code shadow_args w
      with "[] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - apply checked_shadow.
    - by apply no_statement_services.
    - apply (ready_exit_inputs ExitSuppresses).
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
End Verified.
