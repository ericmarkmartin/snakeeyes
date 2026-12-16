From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Interop
  NativeExamples CallStack CallExecution Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP Expression ExpressionFrame FrameSteps
  FrameProjection FrameProducts StackProgram BlockControl Normalize SortCheck InvocationContracts
  GetterHeap SavedGlobalModel ManagerStack ManagerSimple ManagerAssets ManagerLink
  ManagerProjection ManagerSimulation ManagerHeap ManagerMethod ManagerMethodTyping
  ManagerMethodSafety Phases PhaseWP ManagerJobs ManagerControl PublicBinding InlineExpression
  StatementSlots Statements StatementCheck StatementRuns WithTailRuns WithTailWP
  StatementTyping StatementLink StatementProjection
  ShadowProgram ShadowLink.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedWP NormalizedCallbacks ServiceCallbacks GetterHistory ManagerCallbacks WithBindings.

Local Open Scope nat_scope.

Definition native_manager fails :=
  overlay_manager (V:=manager_memory) erase service_fixed (shadow_config fails).
Definition local_api fails := extended_api (Aux:=list nat) (shadow_api fails).
Definition local_methods ptr syms fails t :=
  normalized_methods shadow_dispatch (shadow_api fails) manager_bodies
    (scoped_error t) ptr syms log_hold.

Section Binding.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable fails : bool.
  Local Notation public := (shadow_stack fails).
  Local Notation p := (local_methods ptr syms fails).
  Local Notation m t := (stack_semantics (p t)).
  Local Notation fail t := (reject_call (W:=access_state) (scoped_error t)).
  Local Notation direct t := (stack_semantics
    (generated_methods shadow_dispatch (shadow_api fails) manager_bodies (fail t)
      ptr syms log_hold)).
  Local Notation config := (native_manager fails).
  Local Notation api := (local_api fails).

  Definition local_expressions t := replace_calls api (call (m t)).
  Definition local_context t := stack_context p t config.
  Definition local_program :=
    statement_stack p outer_scope config (keep_segment None) shadow_table.
  Definition local_semantics :=
    evaluate_statement (Name:=string) local_expressions local_context shadow_table outer_scope.

  (* Every handler stack has its own exception-aware fallback. Calls
     execute normalized Python frames and the generated native methods. *)
  Lemma local_method_runs t f xs v r u :
    call (m t) f xs v r u <-> call (direct t) f xs v r u.
  Proof.
    apply (normalized_methods_agree shadow_dispatch (shadow_api fails) manager_bodies
      (scoped_error t) ptr syms log_hold (manager_analyzed ExitSuppresses)).
  Qed.

  Theorem local_program_runs names source code xs v :
    check_parameters shadow_table names (length xs) source = Some code ->
    job_effect (local_program code xs) v None (local_semantics names source xs v) local_pending.
  Proof.
    apply (stack_statement_exact p outer_scope config (method_select (Aux:=list nat) shadow_dispatch)
      api (block_participant api manager_blocks) (block_segment api manager_blocks None)
      (λ t, methods ptr syms log_hold (extended_fallback (Aux:=list nat) (fail t)))
      shadow_table names source code xs v); [apply block_returns|done].
  Qed.

  Lemma local_calls t f xs v r u :
    installed syms v -> call (m t) f xs v r u ->
    call (shadow_calls fails t) f xs (erase v) r (erase u) ∧ stable v u.
  Proof.
    intros Hv Hr. apply local_method_runs in Hr.
    exact (project_calls shadow_dispatch (shadow_api fails) manager_bodies
      (fail t) ptr syms log_hold (manager_native ExitSuppresses) (λ _ _,eq_refl)
      _ _ _ _ _ Hr Hv).
  Qed.

  (* A caught error can be the same object as a returned local.
     Projection preserves identities, assignments and all error paths. *)
  Theorem local_projection :
    scope_projection erase (installed syms) unchanged (shadow_effective fails)
      local_expressions (shadow_models fails) local_context.
  Proof.
    constructor.
    - intros t. apply projection_double.
      + by intros a b _ Hab; rewrite /installed Hab.
      + intros f xs v r u Hr Hv.
        destruct (local_calls _ _ _ _ _ _ Hv Hr) as [Hcall Hstable].
        split; first done. by eapply stable_table.
    - intros t x v r u Hv Hr.
      suff Hentry : enter_context (shadow_models fails t) x (erase v) r (erase u) ∧ stable v u.
      { destruct Hentry as [? Hstable]. split; first done. by eapply stable_table. }
      eapply (project_enter_context erase service_fixed (installed syms) stable
        (shadow_config fails) public p t); try eassumption.
      + intros. apply preserved_refl.
      + intros. by eapply preserved_trans.
      + apply stable_table.
      + apply fixed_statement.
      + apply local_calls.
    - intros t saved reason v r u Hv Hr.
      suff Hexit : leave_context (shadow_models fails t) saved reason
          (erase v) r (erase u) ∧ stable v u.
      { destruct Hexit as [? Hstable]. split; first done. by eapply stable_table. }
      eapply (project_leave_context erase service_fixed (installed syms) stable
        (shadow_config fails) public p t); try eassumption.
      + intros. apply preserved_refl.
      + intros. by eapply preserved_trans.
      + apply fixed_statement.
      + apply local_calls.
  Qed.

  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state manager_memory nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation core := (graph_runtime manager_public γ id
    (method_resources (Aux:=list nat) syms (manager_extra γ))).

  Theorem local_methods_ready t :
    ⊢ call_spec (m t) (physical δ core) (root γ) (stack_call (p t) δ).
  Proof.
    iApply (refine_call_spec (m t) (direct t)).
    { intros f xs v r u. by apply local_method_runs. }
    iApply (normalized_callbacks shadow_dispatch (shadow_api fails) manager_bodies (scoped_error t)
      ptr syms log_hold (manager_native ExitSuppresses) (λ _ _,eq_refl)
      (manager_analyzed ExitSuppresses) γ manager_heap (manager_extra γ) δ).
    - intros w. rewrite /scoped_error. by case_bool_decide; exists (global_plain []).
    - by iIntros (w) "$".
    - apply shadow_ready.
  Qed.
End Binding.
