From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack Interop ContextManager.
From SnakeEyes.Iris Require Import Ownership Size ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding Lockstep HandlerAssets
  ScopedCompletion WithSource WithTransfer WithExamples WithEffects WithClient WithSafety
  Phases PhaseRuns PhaseWP GetterHeap SavedGlobalModel ManagerHeap ManagerMethod
  ManagerMethodTyping ManagerStack ManagerStackRuns ManagerSafety ManagerOutcome ManagerWitness.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerBounds WithBindings WithContract WithHistory.

Local Open Scope nat_scope.

Definition statement_observation c form w log σ out (s : manager_memory * option nat) :=
  timed_observation c form w out (s.1.1.1,s.2) ∧
  s.1.1.2 = statement_log c form w log ∧ preserved σ s.1.2.

Section Execution.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Variable form : header_form.
  Local Notation job := (compiled_statement ptr syms c form).
  Local Notation action := (compiled_evaluation ptr syms c form).
  Local Notation saved := (timed_roots form).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state manager_memory nat); handlersΣ nat].

  (* Method installation suffices for safety and the all-runs
     postcondition, even when no native stack space is promised. *)
  Theorem statement_safe w log σ :
    linked syms σ ->
    adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (((w,log),σ),None) (statement_observation c form w log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (((w,log),σ),None)
      (scoped_exit outer_scope manager_public [] id (λ _, saved) (action ((w,log),σ))).
    { apply (scoped_completion_safe outer_scope manager_public [] id (λ _,saved)
        (action ((w,log),σ)) job ((w,log),σ) saved Σ
        (λ γ v, method_resources syms (manager_extra γ) v None) []).
      - apply manager_closed.
      - apply check_roots_exact. by destruct form,w; vm_compute.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ η δ. by apply statement_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[v τ] err] r Hrun.
    destruct (Hdone rest _ _ Hrun) as (Herr & Hact & Hclosed & Hlive).
    destruct (proj1 (statement_history ptr syms c form w log σ Hlink) _ _ _ Hact)
      as [-> [-> Hp]].
    cbn [fst snd id] in Herr. subst err. done.
  Qed.

  Theorem statement_finishes w log σ :
    linked syms σ -> capacity σ (statement_slots c form w) ->
    let r := timed_outcome c form w in
    ∃ τ, job_finishes job (((w,log),σ),None) r
      (((Replaced,statement_log c form w log),τ),pending r) ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom r.
    destruct (proj2 (statement_history ptr syms c form w log σ Hlink) Hroom) as (τ & Hact & Hp).
    exists τ. split; last done.
    apply (statement_runs ptr syms c form ((w,log),σ)).
    by exists ((Replaced,statement_log c form w log),τ).
  Qed.
End Execution.

Local Notation program c form := (compiled_statement handles symbols_here c form).
Local Notation initial w := (((w,[]),initial_c),None).

Theorem statement_verified c form w :
  let r := timed_outcome c form w in
  (∃ τ, job_finishes (program c form) (initial w) r
     (((Replaced,statement_log c form w []),τ),pending r) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine (program c form))) NotStuck
    (job_start (program c form)) (initial w) (statement_observation c form w [] initial_c).
Proof.
  split.
  - apply statement_finishes; first apply methods_linked.
    exact (capacity_down _ _ _ (statement_capacity c form w) (empty_capacity 1 ltac:(by vm_compute))).
  - by apply statement_safe; apply methods_linked.
Qed.

(* The increment of 2 happened in the generated Echo in either
   execution. The old exit, which calls Echo on None (12), only
   runs when the field lookup happened inside __enter__. *)
Example statement_comparison :
  let w := Installed false in
  (∃ τ, job_finishes (program BodyReturns DirectHeader) (initial w) (Returned (Completed 2))
    (((Replaced,[12;2]),τ),None) ∧ preserved initial_c τ) ∧
  (∃ τ, job_finishes (program BodyReturns FieldHeader) (initial w) (Raised 13)
    (((Replaced,[2]),τ),Some 13) ∧ preserved initial_c τ) ∧
  closing_slots 2 (Returned 2) (Raised 13) = [2;2].
Proof.
  intros w. split; first exact (proj1 (statement_verified BodyReturns DirectHeader w)).
  split; last done. exact (proj1 (statement_verified BodyReturns FieldHeader w)).
Qed.
