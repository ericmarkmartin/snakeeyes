From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import ExpressionTransition StackWP StackRuns StackGraph
  StackProgram NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms CallbackProjection
  CallbackSafety NestedExecution.

Local Open Scope nat_scope.

Section Program.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (nested_methods depth fails ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation args := [10;thunk_id depth].
  Local Notation start := (Dispatching 13 args []).
  Local Notation result := (nested_result fails).
  Local Notation graph := (nest_heap depth tt).

  Theorem nested_safe log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck start (((tt,log),σ),None)
      (λ r s, r = result ∧ s.2 = pending result ∧ s.1.1.2 = retained_result fails log ∧
        preserved σ s.1.2 ∧ heap_closed graph ∧
        Forall (live graph) (exit_identity r :: 13 :: args)).
  Proof.
    intros Hlink.
    destruct (generated_adequate (route_at depth) nested_api (nested_bodies depth fails)
      7 ptr syms log_retain (nest_heap depth) (λ f xs _, nested_arity depth f xs) (λ _ _, eq_refl)
      (λ w, nest_live depth w 7 ltac:(lia)) (nest_checks depth fails)
      13 args tt log σ (nest_closed _ _) (nest_inputs depth tt) Hlink) as [Hdone Hsafe].
    constructor; last done.
    intros rest [[[[] next] τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hstable & Hcall & Habstract & Hheap & Hlive).
    apply (nested_exact depth fails r) in Habstract as ->.
    destruct (proj1 (nested_trace depth fails ptr syms log σ Hlink)
      _ _ _ Hcall) as [_ ->]. done.
  Qed.

  Theorem nested_returns log σ :
    linked syms σ -> capacity σ (S (S depth)) ->
    ∃ τ, stack_terminates p start (((tt,log),σ),None)
      result ((tt,retained_result fails log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (nested_trace depth fails ptr syms log σ Hlink) Hspace)
      as (τ & Hrun & Hstable).
    exists τ. by rewrite call_termination.
  Qed.
End Program.

Lemma empty_capacity n :
  (16 + 16 * Z.of_nat n ≤ max_alloc_end)%Z -> capacity initial_c n.
Proof.
  intros H. exists 16%Z. split; first by exists 2%Z. split; first by vm_compute.
  split; first done. intros p _. apply lookup_empty.
Qed.

(* The concrete example has three simultaneously suspended relays.
   The innermost native call returns to Python before the first
   suspended C caller can resume. *)
Definition nested_example (fails : bool) :=
  let depth := 2 in
  let p := nested_methods depth fails handles symbols_here in
  let args := [10;thunk_id depth] in
  let start := Dispatching 13 args [] in
  let result := nested_result fails in
  let graph := nest_heap depth tt in
  (∃ τ, stack_terminates p start (((tt,[]),initial_c),None)
    result ((tt,retained_result fails []),τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start (((tt,[]),initial_c),None)
    (λ r s, r = result ∧ s.2 = pending result ∧ s.1.1.2 = retained_result fails [] ∧
      preserved initial_c s.1.2 ∧ heap_closed graph ∧
      Forall (live graph) (exit_identity r :: 13 :: args)).

Theorem nested_verified fails : nested_example fails.
Proof.
  split.
  - apply (nested_returns _ _ _ _ _ _ methods_linked), empty_capacity. by vm_compute.
  - by apply nested_safe, methods_linked.
Qed.
