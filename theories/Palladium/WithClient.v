From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes ContextManager
  ExceptionStack Interop NativeStack CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackProgram Phases PhaseWP
  Expression ExpressionMachine ExpressionFrame ExpressionOwnership ExpressionBoundary
  FrameControl FrameSteps Segment InlineExpression SortServices SortOperations ManagerStack ManagerAssets
  ManagerSimple ManagerMethodSafety GetterHeap SavedGlobalModel ManagerHeap ManagerMethod
  ManagerMethodTyping WithSource WithExamples WithCheck WithEffects WithProgram
  WithTyping WithLink WithWP.

Local Open Scope nat_scope.
Definition timed_inputs := [2;7].
Definition timed_table := Pools [] read_names.
Definition timed_roots form := lexical_roots (timed_source form) timed_inputs.
Definition timed_program c form :=
  with_program (manager_program_at c) id outer_scope (manager_config c)
    timed_table timed_inputs (timed_code form).
Definition timed_model c := stack_context (manager_program_at c) outer_scope (manager_config c).

(* One service proof is sufficient. Locals and name slots come from
   the frame, and body(x) invokes the installed mixed call service. *)
Section Service.
  Context {W Slot : Type} `{!objectsG Σ nat}.
  Variable api : expression_runtime W nat.
  Variable model : context_model W nat Slot nat.
  Variable γ : object_names.
  Variable heap : W -> object_heap nat.
  Variable extra : W -> iProp Σ.
  Local Notation policy := (private_roots (λ v _, extra v)).
  Lemma timed_requirements form w :
    (form = FieldHeader -> ∀ held,
      ⊢ supports_expression γ heap policy held w
        (attribute_effect api (ObjectValue 2) (ObjectValue 6))) ->
    with_services api model (timed_source form) timed_inputs (timed_code form) γ heap extra w.
  Proof.
    intros Hread. split.
    - destruct form; first by apply no_services.
      apply (services_local _ _ _ _ _ _ _ _ _ _ _ (ObjectValue 2)); first done.
      apply (services_name _ _ _ _ _ _ _ _ _ _ _ 6); first done.
      split; [intros _; apply Hread; done|done].
    - intros. by apply no_services.
  Qed.
End Service.

Section Verified.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable c : manager_case.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation extra := (λ u, manager_extra γ u None).
  Local Notation rt := (managed_runtime γ η δ manager_heap extra outer_scope).

  Theorem typed_timed_program form w :
    list_roots γ (timed_roots form) -∗ rt w None -∗
    job_wp δ (timed_program c form)
      (with_post rt (root γ) (list_roots γ (timed_roots form)) (timed_action c form) w).
  Proof.
    iIntros "Hl Hw".
    iApply (link_with_direct (manager_program_at c) outer_scope (manager_config c)
      (manager_dispatch c) manager_api (frame_participant manager_api manager_bodies)
      (single_segment manager_api manager_bodies) (callbacks (reject_call (scoped_error outer_scope)))
      (timed_source form) timed_inputs (timed_code form) γ η δ manager_heap extra w
      with "[] Hl Hw").
    - apply frame_returns.
    - done.
    - apply checked_header.
    - apply timed_requirements. intros _ held. apply (entry_support γ c outer_scope).
    - apply ready_exit_inputs.
    - done.
    - exact direct_special.
    - intros. by exists (global_plain []).
    - apply simple_verdict.
    - iIntros "!>" (t). iApply (link_graph_stack (manager_dispatch c) manager_api manager_bodies
        (scoped_error t) γ manager_heap (manager_extra γ) δ).
      + apply manager_native.
      + intros u. rewrite /scoped_error. by case_bool_decide; exists (global_plain []).
      + by iIntros (u) "$".
      + apply manager_ready.
  Qed.
End Verified.
