From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop NativeExamples
  CallStack CallExecution Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackProgram SortCheck
  InvocationContracts GetterHeap SavedGlobalModel ManagerStack ManagerSimple ManagerAssets
  ManagerLink ManagerProjection ManagerSimulation ManagerHeap ManagerMethod ManagerMethodTyping.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  NormalizedCallbacks ServiceCallbacks GetterHistory.

Local Open Scope nat_scope.

Definition manager_memory := ((access_state * list nat) * state)%type.
Definition compiled_config c := overlay_manager (V:=manager_memory) erase service_fixed (manager_config c).
Definition manager_public := method_heap (Aux:=list nat) manager_heap.

Lemma manager_analyzed c f xs w k :
  manager_dispatch c f xs w = PythonFrame k ->
  is_Some (analyze_frame (manager_bodies k) (length xs)).
Proof.
  intros H. apply manager_python in H.
  destruct k; destruct H as [_ ->]; by eexists; reflexivity.
Qed.

Section Methods.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation choose := (manager_dispatch c).
  Local Notation fail t := (reject_call (W:=access_state) (scoped_error t)).
  Definition compiled_manager t :=
    normalized_methods choose manager_api manager_bodies (scoped_error t) ptr syms log_hold.
  Local Notation low t := (stack_semantics (compiled_manager t)).
  Local Notation direct t := (stack_semantics
    (generated_methods choose manager_api manager_bodies (fail t) ptr syms log_hold)).

  Lemma compiled_manager_runs t f xs v r u :
    call (low t) f xs v r u <-> call (direct t) f xs v r u.
  Proof.
    apply (normalized_methods_agree choose manager_api manager_bodies (scoped_error t)
      ptr syms log_hold (manager_analyzed c)).
  Qed.

  (* Only the calls may change native history. Class lookup, the
     transition into a handled scope and its restoration keep it. *)
  Theorem compiled_manager_project x v r u :
    installed syms v ->
    with_context (stack_context compiled_manager outer_scope (compiled_config c))
      (stack_block compiled_manager outer_scope 7) x v r u ->
    with_context (stack_context (manager_program_at c) outer_scope (manager_config c))
      (stack_block (manager_program_at c) outer_scope 7) x (erase v) r (erase u) ∧ stable v u.
  Proof.
    apply (project_with_context erase service_fixed (installed syms) stable (manager_config c)
      (manager_program_at c) compiled_manager outer_scope).
    - intros a. apply preserved_refl.
    - intros a b z. apply preserved_trans.
    - apply stable_table.
    - intros a b [_ Hb]. unfold stable. rewrite Hb. apply preserved_refl.
    - intros t f xs a out b Ha Hrun. apply compiled_manager_runs in Hrun.
      exact (project_calls choose manager_api manager_bodies (fail t) ptr syms log_hold
        (manager_native c) (λ _ _, eq_refl) _ _ _ _ _ Hrun Ha).
  Qed.

  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state manager_memory nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation core := (graph_runtime manager_public γ id
    (method_resources (Aux:=list nat) syms (manager_extra γ))).

  Theorem compiled_manager_link t :
    ⊢ call_spec (low t) (physical δ core) (root γ) (stack_call (compiled_manager t) δ).
  Proof.
    iApply (refine_call_spec (low t) (direct t)).
    { intros f xs v r u. by apply compiled_manager_runs. }
    iApply (normalized_callbacks choose manager_api manager_bodies (scoped_error t)
      ptr syms log_hold (manager_native c) (λ _ _, eq_refl) (manager_analyzed c)
      γ manager_heap (manager_extra γ) δ).
    - intros w. rewrite /scoped_error. by case_bool_decide; exists (global_plain []).
    - by iIntros (w) "$".
    - apply manager_ready.
  Qed.
End Methods.
