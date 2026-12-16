From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects Attributes
  ExceptionStack Interop CallStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Lockstep StackProgram HandlerAssets
  Phases PhaseWP ManagerControl ManagerStack ManagerAssets ManagerSimple ManagerLink
  ManagerSafety SavedGlobalModel GetterHeap ManagerHeap ManagerMethod ManagerMethodTyping.

Definition with_methods c x :=
  manager_program (manager_calls (manager_program_at c) outer_scope (manager_config c) 7) x.

Lemma simple_verdict c : verdict_ready (manager_config c) manager_heap.
Proof.
  intros e obj w _. split; first by exists (exit_test c obj),w.
  intros answer next [-> ->]. split; first done.
  have Hlive : live (manager_heap w) 16 by exists (global_plain []).
  rewrite /exit_test. destruct (Nat.eqb _ _); first done.
  by destruct (Nat.eqb _ _), c.
Qed.

Lemma ready_exit_inputs c :
  exit_inputs_ready manager_heap
    (stack_context (manager_program_at c) outer_scope (manager_config c)) 12.
Proof.
  intros w [a|e] Hlive.
  - apply check_roots_exact. by destruct w; vm_compute.
  - change (Forall (live (manager_heap w)) [18;e;19]).
    constructor; first by exists (global_plain []).
    constructor; first done. constructor; [by exists (global_plain [])|done].
Qed.

Section Link.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable c : manager_case.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation p := (manager_program_at c).
  Local Notation model := (stack_context p outer_scope (manager_config c)).
  Local Notation extra := (λ w, manager_extra γ w None).

  Theorem manager_method_link :
    ⊢ context_spec model (managed_runtime γ η δ manager_heap extra outer_scope)
      (root γ) (stack_block p outer_scope 7) (root γ) (job_binding δ (with_methods c)).
  Proof.
    iApply (link_direct_manager p outer_scope (manager_config c) 7 γ η δ manager_heap extra).
    - intros w. by exists (global_plain []).
    - apply ready_exit_inputs.
    - done.
    - exact direct_special.
    - intros which x w. by exists (global_plain []).
    - apply simple_verdict.
    - iIntros "!>" (t).
      iApply (link_graph_stack (manager_dispatch c) manager_api manager_bodies
        (scoped_error t) γ manager_heap (manager_extra γ) δ).
      + apply manager_native.
      + intros w. rewrite /scoped_error. by case_bool_decide; exists (global_plain []).
      + by iIntros (w) "$".
      + apply manager_ready.
  Qed.
End Link.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].

Theorem with_methods_safe c x w :
  live (manager_heap w) x ->
  adequate (Λ:=sequential_language (job_machine (with_methods c x))) NotStuck
    (job_start (with_methods c x)) (w,None)
    (manager_result (manager_program_at c) outer_scope (manager_config c) 7
      manager_heap [x] x w).
Proof.
  intros Hx. apply (graph_manager_safe (manager_program_at c) outer_scope
    (manager_config c) 7 manager_heap [x] x w resources (λ γ u, manager_extra γ u None) []).
  - apply manager_closed.
  - constructor; first done. constructor; first done.
    apply check_roots_exact. by destruct w; vm_compute.
  - by iIntros (γ) "H _ _"; iFrame.
  - intros Hinv γ η δ. apply manager_method_link.
Qed.
