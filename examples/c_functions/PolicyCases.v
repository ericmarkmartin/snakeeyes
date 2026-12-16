From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects CallStack.
From SnakeEyes.Palladium Require Import ExpressionTransition StackWP StackRuns
  CallbackFrames NestedCalls NestedGraph NestedFrames.
From SnakeEyes.CAPI Require Import NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms NestedSafety
  PolicyAllocations PolicyTrace PolicyCost PolicyClient.

Local Open Scope nat_scope.

Definition policy_verdict depth fails enabled n kept :=
  let p := policy_methods depth fails enabled handles symbols_here in
  let start := Dispatching 13 [10;thunk_id depth] [] in
  let σ := (((tt,[]),initial_c),None) in
  let result := nested_result fails in
  let graph := nest_heap depth tt in
  (∃ τ, stack_terminates p start σ result ((tt,kept),τ) ∧
    record_count τ = 2 * n ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start σ
    (λ r s, r = result ∧ s.2 = pending result ∧ s.1.1.2 = kept ∧
      record_count s.1.2 = 2 * n ∧ preserved initial_c s.1.2 ∧
      heap_closed graph ∧ Forall (live graph) (exit_identity r :: [13;10;thunk_id depth])).

Theorem policy_verified depth fails enabled :
  (16 + 16 * Z.of_nat (callback_pairs depth fails enabled) ≤ max_alloc_end)%Z ->
  policy_verdict depth fails enabled (callback_pairs depth fails enabled)
    (policy_log fails enabled []).
Proof.
  intros Hroom. split.
  - exact (policy_returns depth fails enabled handles symbols_here [] initial_c
      methods_linked (empty_capacity _ Hroom)).
  - exact (policy_safe depth fails enabled handles symbols_here [] initial_c methods_linked).
Qed.

(* In one call, the odd thunk arguments select the generated Relay
   method. The even ones select the ordinary Python forwarding body.
   Success adds one generated Echo entry. Failure raises inside Python. *)
Theorem alternate_verified depth (fails : bool) :
  let n := Nat.div2 (S depth) + (if fails then 0 else 1) in
  (16 + 16 * Z.of_nat n ≤ max_alloc_end)%Z ->
  policy_verdict depth fails alternate n (if fails then [] else [11]).
Proof.
  cbn zeta. rewrite -alternate_pairs.
  replace (if fails then [] else [11]) with (policy_log fails alternate [])
    by (destruct fails; reflexivity). apply policy_verified.
Qed.

Example alternating_success : policy_verdict 20 false alternate 11 [11].
Proof. exact (alternate_verified 20 false ltac:(by vm_compute)). Qed.

Example alternating_failure : policy_verdict 20 true alternate 10 [].
Proof. exact (alternate_verified 20 true ltac:(by vm_compute)). Qed.
