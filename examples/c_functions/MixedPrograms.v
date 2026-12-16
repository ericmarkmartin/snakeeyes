From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Lookup HookOverride RetainedHook NativeExamples
  CallStack.
From SnakeEyes.Palladium Require Import ExpressionHook StackRuns StackCallbacks.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedRefinement.

(* Object addresses here are opaque handles into the abstract world.
   Generated C code only copies and passes them. Only the C stack and
   method table need to reside in Caesium's state in this example. *)
Definition handle (x : nat) : loc :=
  (ProvAlloc (Some (Z.of_nat x + 3)), 1024 + 16 * Z.of_nat x).

Definition handles : pointers nat.
Proof.
  refine (Pointers handle _ _).
  - intros x y Heq. have H := f_equal snd Heq. cbn [handle snd] in H. lia.
  - intros x H. discriminate.
Defined.

Definition symbols_here := Symbols 64 80 96 112 ltac:(discriminate).

Definition initial_c :=
  {| st_heap := {| hs_heap := ∅; hs_allocs := ∅ |};
     st_fntbl := <[64 := method_body symbols_here Echo]>
       (<[80 := method_body symbols_here Relay]> ∅) |}.

Lemma methods_linked : linked symbols_here initial_c.
Proof.
  split; [intros []|split]; cbn [initial_c st_fntbl symbols_here method_address
    invoke_at increment_at echo_at relay_at]; by simplify_map_eq.
Qed.

Lemma initial_c_valid : heap_state_invariant initial_c.(st_heap).
Proof.
  unfold heap_state_invariant, heap_state_heap_cell_in_range_alloc,
    heap_state_heap_cell_alloc_alive, heap_state_alloc_in_range,
    heap_state_alloc_disjoint, heap_state_alloc_alive_in_heap.
  split_and!; intros; simpl in *; simplify_map_eq.
Qed.

Lemma initial_c_space : room_for_pair initial_c.
Proof.
  exists 1,16,2,32. unfold room. cbn [initial_c st_heap hs_heap hs_allocs].
  have Hempty (p : addr) n : heap_range_free ∅ p n by intros i Hi; apply lookup_empty.
  have H16 : has_layout_loc (slot 1 16) (ot_layout PtrOp).
  { unfold has_layout_loc, aligned_to. case_match; last done. by exists 2. }
  have H32 : has_layout_loc (slot 2 32) (ot_layout PtrOp).
  { unfold has_layout_loc, aligned_to. case_match; last done. by exists 4. }
  split_and!; try apply lookup_empty; try apply Hempty; try done; by vm_compute.
Qed.

Local Open Scope nat_scope.

Definition executes model fn x r u log :=
  ∃ τ, stack_terminates (mixed_program handles symbols_here model)
    (Dispatching 13 [fn;x] []) (((hook_start,[]),initial_c),None)
    r ((u,log),τ) ∧ restored symbols_here initial_c τ.

(* Python caller -> generated client_echo -> Py_IncRef import. *)
Example python_echo :
  executes (retained_lookup plain_hooks) 15 11 (Returned 11) hook_start [11].
Proof.
  apply (realize_echo handles symbols_here _ _ [] initial_c 11 _ _
    methods_linked initial_c_valid initial_c_space).
  by rewrite call_termination stack_echo_call.
Qed.

(* Python caller -> generated client_relay -> Python reader of
   obj.field -> the suspended C return -> the outer caller. *)
Example python_reentry :
  executes (retained_lookup plain_hooks) 10 11 (Returned 6) retained_success [].
Proof.
  apply (realize_relay handles symbols_here _ [] initial_c _ _
    methods_linked initial_c_valid initial_c_space).
  by apply (stack_relay_trace _ _ _ retained_first).
Qed.

Example python_reentry_error :
  executes (retained_lookup propagate_base) 10 11 (Raised 7) retained_error [].
Proof.
  apply (realize_relay handles symbols_here _ [] initial_c _ _
    methods_linked initial_c_valid initial_c_space).
  by apply (stack_relay_trace _ _ _ (retained_failure propagate_base eq_refl)).
Qed.
