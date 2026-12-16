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
  MixedPrograms NestedSafety ManagerCallbacks ManagerClient ManagerBounds ManagerHistory SuppressionHistory CompiledSuppression.

Local Open Scope nat_scope.

Local Notation start := (Installed false).
Definition compiled_twice_post c log σ out (s : manager_memory * option nat) :=
  twice_post c out (s.1.1.1,s.2) ∧ s.1.1.2 = manager_log c start log ∧ preserved σ s.1.2.

Section Execution.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation model := (stack_context p outer_scope (compiled_config c)).
  Local Notation body := (stack_block p outer_scope 7).
  Local Notation one := (compiled_with ptr syms c).
  Local Notation job := (compiled_twice ptr syms c).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state manager_memory nat); handlersΣ nat].

  Theorem compiled_twice_safe log σ :
    linked syms σ ->
    adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (((start,log),σ),None) (compiled_twice_post c log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (((start,log),σ),None)
      (blocks_exit model body body outer_scope manager_public [2] 2 2 ((start,log),σ)).
    { apply (graph_two_blocks model body body outer_scope manager_public [2] 2 2
        ((start,log),σ) one one Σ (λ γ v, method_resources syms (manager_extra γ) v None) []).
      - apply manager_closed.
      - by apply check_roots_exact; vm_compute.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ η δ. iSplit; iApply compiled_with_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[v τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (Herr & Hact & Hclosed & Hlive).
    destruct (proj1 (twice_history ptr syms c log σ Hlink) _ _ _ Hact) as [-> [-> Hp]].
    cbn [fst snd] in Herr. subst err. done.
  Qed.

  Theorem compiled_twice_finishes log σ :
    linked syms σ -> capacity σ (manager_slots c start) ->
    let r := twice_result c in
    ∃ τ, job_finishes job (((start,log),σ),None) r
      (((Replaced,manager_log c start log),τ),pending r.2) ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom r.
    destruct (proj2 (twice_history ptr syms c log σ Hlink) Hroom) as (τ & Hact & Hp).
    exists τ. split; last done. apply twice_job.
    by exists ((Replaced,manager_log c start log),τ).
  Qed.
End Execution.

Local Notation job c := (compiled_twice handles symbols_here c).
Local Notation initial := (((start,[]),initial_c),None).

Theorem compiled_twice_verified c :
  let r := twice_result c in
  (∃ τ, job_finishes (job c) initial r
     (((Replaced,manager_log c start []),τ),pending r.2) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine (job c))) NotStuck
    (job_start (job c)) initial (compiled_twice_post c [] initial_c).
Proof.
  split.
  - apply compiled_twice_finishes; first apply methods_linked.
    exact (capacity_down _ _ _ (one_slot c start) (empty_capacity 1 ltac:(by vm_compute))).
  - by apply compiled_twice_safe; apply methods_linked.
Qed.

(* The first exit echoes the exception it suppresses. The second
   activation leaves that increment in place and raises a new error. *)
Example resumed_exit_error :
  ∃ τ, job_finishes (job ExitSuppresses) initial (true,Raised 17)
    (((Replaced,[13]),τ),Some 17) ∧ preserved initial_c τ.
Proof. exact (proj1 (compiled_twice_verified ExitSuppresses)). Qed.
