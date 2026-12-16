From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack Interop ContextManager.
From SnakeEyes.Iris Require Import Ownership Size ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding Lockstep HandlerAssets
  Phases PhaseRuns PhaseWP GetterHeap SavedGlobalModel ManagerHeap ManagerMethod
  ManagerMethodTyping ManagerStack ManagerStackRuns ManagerSafety ManagerOutcome ManagerWitness.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerClient ManagerBounds ManagerHistory.

Local Open Scope nat_scope.

Definition compiled_observation c w log σ out (s : manager_memory * option nat) :=
  manager_observation c w out (s.1.1.1,s.2) ∧ s.1.1.2 = manager_log c w log ∧ preserved σ s.1.2.

Section Execution.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation job := (compiled_with ptr syms c 2).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state manager_memory nat); handlersΣ nat].

  (* No assumption on available stack space is needed to characterize
     all normal and exceptional completions, or to rule out stuckness. *)
  Theorem compiled_with_safe w log σ :
    linked syms σ ->
    adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (((w,log),σ),None) (compiled_observation c w log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (((w,log),σ),None)
      (manager_result p outer_scope (compiled_config c) 7 manager_public [2] 2 ((w,log),σ)).
    { apply (graph_manager_safe p outer_scope (compiled_config c) 7 manager_public [2] 2
        ((w,log),σ) Σ (λ γ v, method_resources syms (manager_extra γ) v None) []).
      - apply manager_closed.
      - apply check_roots_exact. by destruct w; vm_compute.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ η δ. apply compiled_with_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[v τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (Herr & Hact & Hclosed & Hlive).
    destruct (proj1 (manager_history ptr syms c w log σ Hlink) _ _ _ Hact) as [-> [-> Hp]].
    cbn [fst snd] in Herr. subst err. done.
  Qed.

  Theorem compiled_with_finishes w log σ :
    linked syms σ -> capacity σ (manager_slots c w) ->
    let r := manager_outcome c w in
    ∃ τ, job_finishes job (((w,log),σ),None) r (((Replaced,manager_log c w log),τ),pending r)
      ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom r.
    destruct (proj2 (manager_history ptr syms c w log σ Hlink) Hroom) as (τ & Hact & Hp).
    exists τ. split; last done.
    apply (stack_manager_exact p outer_scope (compiled_config c) 7 2 ((w,log),σ)).
    by exists ((Replaced,manager_log c w log),τ).
  Qed.
End Execution.

Local Notation program c := (compiled_with handles symbols_here c 2).
Local Notation start w := (((w,[]),initial_c),None).

Theorem compiled_manager_verified c w :
  let r := manager_outcome c w in
  (∃ τ, job_finishes (program c) (start w) r
     (((Replaced,manager_log c w []),τ),pending r) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine (program c))) NotStuck
    (job_start (program c)) (start w) (compiled_observation c w [] initial_c).
Proof.
  split.
  - apply compiled_with_finishes; first apply methods_linked.
    exact (capacity_down _ _ _ (one_slot c w) (empty_capacity 1 ltac:(by vm_compute))).
  - by apply compiled_with_safe; apply methods_linked.
Qed.
