From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Interop
  NativeExamples CallStack CallExecution Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame FrameSteps
  FrameProjection FrameProducts StackProgram BlockControl Normalize SortCheck InvocationContracts
  GetterHeap SavedGlobalModel ManagerStack ManagerSimple ManagerAssets ManagerLink
  ManagerProjection ManagerSimulation ManagerHeap ManagerMethod ManagerMethodTyping
  ManagerMethodSafety Phases PhaseWP ManagerJobs ManagerControl PublicBinding InlineExpression
  StatementSlots Statements StatementCheck StatementRuns WithTailRuns WithTailWP
  StatementTyping StatementLink StatementGraph StatementProjection StatementServices
  ShadowProgram ShadowLink.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedWP NormalizedCallbacks ServiceCallbacks GetterHistory ManagerCallbacks WithBindings
  StatementBindings.

Local Open Scope nat_scope.

Section Contract.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable fails : bool.
  Variable identity : nat.
  Variable names : list string.
  Variable source : Stmt.statement string.
  Variable code : Stmt.code.
  Variable xs : list nat.
  Hypothesis checked : check_parameters shadow_table names (length xs) source = Some code.
  Local Notation low := (local_expressions ptr syms fails).
  Local Notation context := (local_context ptr syms fails).
  Local Notation high := (shadow_effective fails).
  Local Notation model := (shadow_models fails).
  Local Notation api := (local_api fails).
  Local Notation p := (local_methods ptr syms fails).
  Local Notation job := (local_program ptr syms fails code).
  Local Notation action := (local_semantics ptr syms fails names source).
  Local Notation public := (evaluate_statement high model shadow_table outer_scope names source).

  Theorem local_program_projects :
    projects_answer erase (installed syms) (public xs) (action xs).
  Proof.
    apply parameters_valid in checked as (_ & Hlen & Hcheck).
    exact (project_statement _ _ _ _ _ _ _ (local_projection ptr syms fails)
      shadow_table outer_scope names source code xs Hlen Hcheck).
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state manager_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation extra := (λ v, method_resources (Aux:=list nat) syms (manager_extra γ) v None).
  Local Notation rt := (managed_runtime γ η δ manager_public extra outer_scope).
  Local Notation visible := (public_state erase (installed syms) rt).
  Local Notation fixed := (list_roots γ (fixed_slots identity shadow_table)).
  Local Notation services api' heap more :=
    (λ t, statement_services (api' t) shadow_table γ heap more).
  Local Notation ready :=
    (statement_needs high model shadow_table
      (services high manager_heap (λ u, manager_extra γ u None))
      outer_scope names source code xs).

  Lemma local_program_services v :
    installed syms v -> ready (erase v) ->
    statement_needs low context shadow_table (services low manager_public extra)
      outer_scope names source code xs v.
  Proof.
    intros Hv Hready. apply parameters_valid in checked as (_ & Hlen & Hcheck).
    refine (project_statement_services _ _ _ _ _ _ _ (local_projection ptr syms fails)
      shadow_table γ manager_heap (λ u, manager_extra γ u None) (λ z, ⌜installed syms z⌝%I)
      _ outer_scope names source code xs v Hlen Hcheck Hv Hready).
    by intros a b _ Hb _; iIntros "_"; iModIntro.
  Qed.

  Theorem local_program_link v :
    installed syms v -> ready (erase v) ->
    ⊢ statement_spec rt (root γ) fixed δ action job xs v.
  Proof.
    intros Hv Hready. iIntros "Hf Hxs Hw".
    iApply (link_direct_statement p outer_scope (native_manager fails)
      (method_select (Aux:=list nat) shadow_dispatch) api
      (block_participant api manager_blocks) (block_segment api manager_blocks None)
      (λ t, methods ptr syms log_hold (extended_fallback (Aux:=list nat)
        (reject_call (W:=access_state) (scoped_error t))))
      shadow_table identity γ η δ manager_public extra names source code xs v
      with "[] Hf Hxs Hw").
    - apply block_returns.
    - done.
    - done.
    - by apply local_program_services.
    - intros t u r. exact (ready_exit_inputs ExitSuppresses (erase u) r).
    - done.
    - apply overlay_direct. exact direct_special.
    - intros which x u. by exists (global_plain []).
    - apply (overlay_verdict erase service_fixed _ manager_heap).
      + by intros.
      + intros [[u l] σ] [[w k] τ] [Hl Hσ] Hw.
        cbn [fst snd erase] in *. by subst.
      + apply (simple_verdict ExitSuppresses).
    - iIntros "!>" (t). iApply (local_methods_ready ptr syms fails γ δ t).
  Qed.

  (* The client keeps the precise runtime relation on visible worlds
     even when the C participant changes its own memory and history. *)
  Theorem local_program_contract w :
    ready w -> ⊢ statement_spec visible (root γ) fixed δ public job xs w.
  Proof.
    intros Hready.
    apply (project_statement_wp erase (installed syms) _ action rt).
    - apply local_program_projects.
    - intros v Hv Hw. apply local_program_link; first done. by rewrite Hw.
  Qed.
End Contract.
