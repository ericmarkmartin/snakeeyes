From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionProduct StackWP StackGraph
  StackProgram Phases PhaseRuns JobFrame JobFrameRuns JobFrameWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeHistory
  NativeResume NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CallbackGraph MixedWP.
From SnakeEyes.Iris Require Import ExceptionStack.
From SnakeEyes.Runtime Require Import CheckGraph ExceptionStack.
From SnakeEyes.Palladium Require Import StackRuns HandlerAssets WithTailRuns StatementSlots
  StatementFrame ExpressionTransition CatchHeap CatchProgram ReboundProgram ReboundRelay ReboundRelaySafety.
From SnakeEyes.Examples.CFunctions Require Import TaskCallbacks CallbackBounds GetterHistory
  ReboundBinding ReboundHistory.
From SnakeEyes.Examples.CFunctions Require Import ReboundNative MixedPrograms NestedSafety.

Local Open Scope nat_scope.

Section Nested.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable suppress : bool.
  Variable w : link_world.
  Variable log : list nat.
  Variable σ : state.
  Local Notation p := (nested_manager ptr syms suppress).
  Local Notation m := (stack_semantics p).
  Local Notation low := (Dispatching 50 [49] []).
  Local Notation initial := (((w,log),σ),None).
  Local Notation trace := (nested_manager_bound ptr syms suppress w log).
  Local Notation answer := (rebound_answer suppress).
  Local Notation final := (w,rebound_log suppress log).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state rebound_memory nat); handlersΣ nat].
  Local Notation extra := (λ (_ : link_world) (_ : option nat),(emp%I : iProp resources)).
  Local Notation service := (method_resources (Aux:=list nat) syms extra).

  (* The native client holds a pointer to the zero-argument
     callable. Every other input becomes a root of its private
     frame, including the handles used by nested manager methods. *)
  Theorem relay_manager_safe :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck low initial
      (λ r s, r = answer ∧ s.2 = pending r ∧ s.1.1 = final ∧ preserved σ s.1.2 ∧
        heap_closed (rebound_heap w) ∧
        Forall (live (rebound_heap w)) (exit_identity r :: 50 :: [49])).
  Proof.
    intros Hlink.
    enough (adequate (Λ:=stack_language p) NotStuck low initial
      (λ out s, s.2 = pending out ∧ stack_graph_exit m rebound_public 50 [49]
        ((w,log),σ) out s.1)) as Hsafe.
    { destruct Hsafe as [Hdone Hsteps]. constructor; last done.
      intros rest [[pair τ] err] r Hrun.
      destruct (Hdone rest _ _ Hrun) as (He & Hr & Hclosed & Hlive).
      destruct (proj1 (trace σ Hlink) _ _ _ Hr) as [-> [-> Hp]]. done. }
    apply (graph_stack_safe p m rebound_public resources (λ _,service)
      50 [49] ((w,log),σ) []).
    - apply rebound_closed.
    - apply check_roots_exact. by vm_compute.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ δ. exact (nested_manager_calls ptr syms suppress γ δ).
  Qed.

  Theorem relay_manager_projects r u τ :
    linked syms σ -> stack_terminates p low initial r (u,τ) ->
    stack_terminates (outer_program suppress) low (w,None) r u.1 ∧
      u.2 = rebound_log suppress log ∧ preserved σ τ.
  Proof.
    rewrite call_termination outer_returns.
    intros Hlink Hrun. by destruct (proj1 (trace σ Hlink) _ _ _ Hrun) as [-> [-> Hp]].
  Qed.

  (* Room for two active native invocations suffices. Relay's
     storage stays live across all nested calls. Individual Echo
     invocations need no simultaneous space for one another. *)
  Theorem relay_manager_compare :
    linked syms σ -> capacity σ 2 ->
    ∀ r after, stack_terminates (outer_program suppress) low (w,None) r after <->
      ∃ τ, stack_terminates p low initial r ((after,rebound_log suppress log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom r after. split.
    - rewrite outer_returns. intros [-> ->].
      destruct (proj2 (trace σ Hlink) Hroom) as (τ & Hrun & Hp).
      exists τ. by rewrite call_termination.
    - intros (τ & Hrun & _). exact (proj1 (relay_manager_projects _ _ _ Hlink Hrun)).
  Qed.
End Nested.

Theorem relay_manager_verified suppress :
  let p := nested_manager handles symbols_here suppress in
  let start := Dispatching 50 [49] [] in
  let initial := (((unlinked,[]),initial_c),None) in
  let answer := rebound_answer suppress in
  let final := (unlinked,rebound_log suppress []) in
  (∃ τ, stack_terminates p start initial answer (final,τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start initial
    (λ r s, r = answer ∧ s.2 = pending r ∧ s.1.1 = final ∧ preserved initial_c s.1.2 ∧
      heap_closed (rebound_heap unlinked) ∧
      Forall (live (rebound_heap unlinked)) (exit_identity r :: 50 :: [49])).
Proof.
  split.
  - apply (relay_manager_compare handles symbols_here suppress unlinked [] initial_c
      methods_linked (empty_capacity 2 ltac:(by vm_compute))).
    exact (proj1 (outer_verified suppress)).
  - exact (relay_manager_safe handles symbols_here suppress unlinked [] initial_c methods_linked).
Qed.
