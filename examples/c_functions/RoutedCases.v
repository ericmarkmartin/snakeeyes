From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects CallStack.
From SnakeEyes.Palladium Require Import ExpressionTransition StackWP StackRuns
  CallbackFrames SavedGlobalModel RoutedField RoutedSafety.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms NestedSafety
  PolicyAllocations RoutedHistory RoutedClient.

Local Open Scope nat_scope.
Import FieldDispatch.

Definition routed_verdict enabled w history entries :=
  let p := compiled_field enabled handles symbols_here in
  let start := Dispatching 3 inputs [] in
  let σ := (((w,[]),initial_c),None) in
  let graph := binding_heap EchoInstalled in
  (∃ τ, stack_terminates p start σ (switch_answer w) ((EchoInstalled,history),τ) ∧
    record_count τ = 2 * entries ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start σ
    (λ r s, r = switch_answer w ∧ s.2 = pending r ∧ s.1.1.1 = EchoInstalled ∧
      s.1.1.2 = history ∧ record_count s.1.2 = 2 * entries ∧ preserved initial_c s.1.2 ∧
      heap_closed graph ∧ Forall (live graph) (exit_identity r :: 3 :: inputs)).

Theorem routed_verified enabled w :
  routed_verdict enabled w (dispatch_history enabled w []) (total_entries enabled w).
Proof.
  split.
  - have Hspace := capacity_down initial_c _ _ (at_most_one_pair enabled w)
      (empty_capacity 1 ltac:(by vm_compute)).
    exact (compiled_field_returns enabled handles symbols_here w [] initial_c methods_linked Hspace).
  - exact (compiled_field_safe enabled handles symbols_here w [] initial_c methods_linked).
Qed.

(* Same final result, same receiver and same number of native entries.
   The private import records which side of the getter saw the native one. *)
Example native_after_getter :
  routed_verdict (route_by_namespace true false) PickInstalled [(EchoInstalled,2)] 1.
Proof. exact (routed_verified (route_by_namespace true false) PickInstalled). Qed.

Example native_before_getter :
  routed_verdict (route_by_namespace false true) PickInstalled [(PickInstalled,2)] 1.
Proof. exact (routed_verified (route_by_namespace false true) PickInstalled). Qed.

Example getter_unwinds :
  routed_verdict (route_by_namespace false true) PickAndRaise [(PickAndRaise,2)] 1 ∧
  routed_verdict (route_by_namespace true false) PickAndRaise [] 0.
Proof. split.
  - exact (routed_verified (route_by_namespace false true) PickAndRaise).
  - exact (routed_verified (route_by_namespace true false) PickAndRaise). Qed.

Example native_twice :
  required_pairs PythonCallbacks.none PickInstalled = 1 ∧
  routed_verdict PythonCallbacks.none PickInstalled [(EchoInstalled,2);(PickInstalled,2)] 2.
Proof. split; first done. exact (routed_verified PythonCallbacks.none PickInstalled). Qed.

Theorem stale_selection_impossible r t τ :
  ¬stack_terminates (compiled_field (route_by_namespace true false) handles symbols_here)
    (Dispatching 3 inputs []) (((PickInstalled,[]),initial_c),None) r ((t,[]),τ).
Proof.
  intros H. destruct (exact_history _ _ _ _ _ _ _ _ _ _ methods_linked H) as [He _].
  discriminate.
Qed.
