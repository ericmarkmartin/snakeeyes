From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack Interop ContextManager.
From SnakeEyes.Iris Require Import Ownership Size ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding Lockstep SequentialWP HandlerAssets PublicBinding
  Phases PhaseRuns PhaseWP GetterHeap SavedGlobalModel ManagerHeap ManagerMethod
  ManagerMethodTyping ManagerStack ManagerStackRuns ManagerSafety ManagerOutcome ManagerWitness ManagerAssets AfterSuppression SuppressionGraph
  SuppressionResult SuppressionClient SuppressionSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerClient ManagerBounds ManagerHistory SuppressionHistory.

Local Open Scope nat_scope.

Local Notation start := (Installed false).

Section Calls.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation model := (stack_context p outer_scope (compiled_config c)).
  Local Notation body := (stack_block p outer_scope 7).
  Local Notation action := (with_context model body 2).
  Local Notation trace := (suppression_trace action action).
  Local Notation one := (compiled_with ptr syms c).
  Definition compiled_twice := after_suppression (one 2) (one 2).

  (* Only ExitSuppresses can start a second activation. Its next
     block and the replacement exit are both rejected before C entry. *)
  Theorem twice_history log :
    history syms trace (start,log) (manager_slots c start)
      (twice_result c) (Replaced,manager_log c start log).
  Proof.
    pose (k := manager_slots c Replaced).
    pose (next := manager_log c Replaced (manager_log c start log)).
    have Hlog : (if (twice_result c).1 then (Replaced,next) else (Replaced,manager_log c start log))
        = (Replaced,manager_log c start log) by destruct c.
    have Hslots : Nat.max (manager_slots c start) (if (twice_result c).1 then k else 0) =
        manager_slots c start by destruct c.
    have H := history_suppression syms action action (start,log) _ (first_outcome c)
      (Replaced,manager_log c start log) k (later_outcome c) (Replaced,next)
      (manager_history ptr syms c start log)
      (λ _, manager_history ptr syms c Replaced (manager_log c start log)).
    by rewrite -Hslots -Hlog.
  Qed.

  Theorem twice_job w r σ :
    job_finishes compiled_twice (w,None) r σ <->
    ∃ u, trace w r u ∧ σ = (u,pending r.2).
  Proof.
    have Hjob := stack_manager_exact p outer_scope (compiled_config c) 7 2.
    exact (after_suppression_effect action action _ _ _ (Hjob w) Hjob r σ).
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state manager_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation extra := (λ v, method_resources (Aux:=list nat) syms (manager_extra γ) v None).
  Local Notation rt := (managed_runtime γ η δ manager_public extra outer_scope).
  Local Notation public := (public_state erase (installed syms) rt).

  (* The client contract can be used without exposing the concrete
     allocation or increment history to the caller. *)
  Theorem generated_manager_client :
    root γ 2 -∗ root γ 2 -∗ public start None -∗
    job_wp δ compiled_twice (manager_client_post c public (root γ)).
  Proof.
    iIntros "H1 H2 Hw".
    iPoseProof (checked_manager_client ptr syms c γ η δ) as "#H".
    iApply (manager_client c public (root γ) δ one one with "H H H1 H2 Hw").
  Qed.
End Calls.
