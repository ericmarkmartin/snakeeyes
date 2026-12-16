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
  MixedWP NormalizedCallbacks ServiceCallbacks GetterHistory ManagerCallbacks.

Local Open Scope nat_scope.

Definition compiled_operand_api := extended_api (Aux:=list nat) manager_api.
Definition manager_blocks k := normalize_body (manager_bodies k).
Definition unchanged (v t : manager_memory) := v.1.2 = t.1.2 ∧ v.2 = t.2.

Section Bind.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation public := (manager_program_at c).
  Local Notation invoke t := (call (stack_semantics (p t))).
  Local Notation abstract t := (call (manager_calls_at c t)).
  Local Notation config := (compiled_config c).
  Local Notation api := compiled_operand_api.
  Local Notation pure := (managed_api c outer_scope).
  Definition compiled_operand := replace_calls api (invoke outer_scope).
  Definition compiled_context := stack_context p outer_scope config.
  Definition compiled_statement form :=
    with_program p (keep_segment None) outer_scope config timed_table timed_inputs (timed_code form).
  Definition compiled_evaluation form :=
    evaluate_with compiled_operand (timed_source form) timed_inputs compiled_context.

  Lemma emitted_header form : emit_with (timed_source form) (length timed_inputs) =
      Some (timed_code form).
  Proof.
    exact (proj1 (proj1 (object_with_iff _ timed_inputs _) (checked_header form))).
  Qed.

  (* The shared stack runs normalized Python methods, generated C
     bodies, and the header and suite of the enclosing statement. *)
  Theorem statement_runs form v :
    job_effect (compiled_statement form) v None (compiled_evaluation form v) pending.
  Proof.
    apply (with_program_exact p outer_scope config (method_select (Aux:=list nat)
      (manager_dispatch c)) api (block_participant api manager_blocks)
      (block_segment api manager_blocks None)
      (methods ptr syms log_hold (extended_fallback (Aux:=list nat)
        (reject_call (W:=access_state) (scoped_error outer_scope))))
      (timed_source form) timed_inputs (timed_code form) v).
    - apply block_returns.
    - done.
    - apply emitted_header.
  Qed.

  Lemma statement_calls s f xs v r u :
    installed syms v -> invoke s f xs v r u ->
    abstract s f xs (erase v) r (erase u) ∧ stable v u.
  Proof.
    intros Hv H. apply compiled_manager_runs in H.
    exact (project_calls (manager_dispatch c) manager_api manager_bodies
      (reject_call (scoped_error s)) ptr syms log_hold
      (manager_native c) (λ _ _,eq_refl) _ _ _ _ _ H Hv).
  Qed.

  Lemma statement_projection :
    frame_projection erase (installed syms) unchanged pure compiled_operand.
  Proof.
    apply projection_double.
    - by intros a b _ Hab; rewrite /installed Hab.
    - intros f xs v r t Hr Hv.
      destruct (statement_calls _ _ _ _ _ _ Hv Hr) as [Hcall Hstable].
      split; first done. by eapply stable_table.
  Qed.

  Lemma fixed_statement (v t : manager_memory) : service_fixed v t -> stable v t.
  Proof. intros [_ Heq]. unfold stable. rewrite Heq. apply preserved_refl. Qed.

  Lemma statement_entry x v r t :
    installed syms v -> enter_context compiled_context x v r t ->
    enter_context (timed_model c) x (erase v) r (erase t) ∧ installed syms t.
  Proof.
    intros Hv H.
    suff Hentry : enter_context (timed_model c) x (erase v) r (erase t) ∧ stable v t.
    { destruct Hentry as [? Hstable]. split; first done. by eapply stable_table. }
    eapply (project_enter_context erase service_fixed (installed syms) stable
      (manager_config c) public p outer_scope); try eassumption.
    - intros. apply preserved_refl.
    - intros. by eapply preserved_trans.
    - apply stable_table.
    - apply fixed_statement.
    - apply statement_calls.
  Qed.

  Lemma statement_exit saved (reason : api_result nat nat) v r t :
    installed syms v -> leave_context compiled_context saved reason v r t ->
    leave_context (timed_model c) saved reason (erase v) r (erase t) ∧ installed syms t.
  Proof.
    intros Hv H.
    suff Hexit : leave_context (timed_model c) saved reason (erase v) r (erase t) ∧ stable v t.
    { destruct Hexit as [? Hstable]. split; first done. by eapply stable_table. }
    eapply (project_leave_context erase service_fixed (installed syms) stable
      (manager_config c) public p outer_scope); try eassumption.
    - intros. apply preserved_refl.
    - intros. by eapply preserved_trans.
    - apply fixed_statement.
    - apply statement_calls.
  Qed.

  Theorem statement_refines form v out u :
    installed syms v -> compiled_evaluation form v out u ->
    timed_action c form (erase v) out (erase u) ∧ installed syms u.
  Proof.
    exact (project_with erase (installed syms) unchanged pure compiled_operand
      statement_projection (timed_model c) compiled_context
      (timed_source form) timed_inputs (timed_code form)
      (emitted_header form) statement_entry statement_exit v out u).
  Qed.
End Bind.
