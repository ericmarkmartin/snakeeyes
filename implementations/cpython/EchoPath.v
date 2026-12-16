From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result HookOverride NativeExamples CallStack.
From SnakeEyes.Palladium Require Import ExpressionHookOwnership StackWP StackRuns StackCallbacks.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeSpace NativeClosed
  NativeWitness NativeSegment NativeExecute.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import ReferenceCounts EchoAdequacy MixedEcho EchoInstance.

Local Open Scope Z_scope.

(* Seven stack slots. Echo takes two arguments and the three generated
   CPython functions take one each. Py_INCREF also has two locals. *)
Definition echo_slot (base : alloc_id) (i : nat) : loc := slot (base + i) (4096 + 16 * i).
Definition echo_slots base := echo_slot base <$> seq 0 7.
Definition echo_expr := Call (Val (fn_loc 64)) (Val <$> pair_values NULL_loc (handle 11)).
Definition echo_trial base σ := execute 48 (echo_slots base) echo_expr σ.

Definition dead_slot (base : alloc_id) (i : nat) (m : allocs) :=
  let size := if decide (i < 5)%nat then bytes_per_addr else bytes_per_int u32 in
  <[base + i := Allocation (echo_slot base i).2 size false StackAlloc]> m.
Definition cleaned n :=
  let hs := st_heap (echo_start_state n) in
  {| hs_heap := hs_heap hs;
     hs_allocs := foldr (dead_slot 20) (hs_allocs hs) (seq 0 7) |}.

Definition reached n k :=
  match echo_trial 20 (echo_start_state n) with
  | Accepted r _ => r.(output) = val_of_loc (handle 11) ∧
      st_heap r.(final) = cleaned k ∧ r.(unused) = []
  | Rejected => False
  end.

Definition echo_end_state k : state :=
  {| st_heap := cleaned k; st_fntbl := echo_table |}.

Lemma reached_path n k :
  reached n k -> native_path (to_rtexpr echo_expr) (echo_start_state n)
    (val_of_loc (handle 11)) (echo_end_state k).
Proof.
  unfold reached. destruct (echo_trial 20 (echo_start_state n)) as [r Hr|]; last done.
  intros (Hv & Hhs & _). have Hpath := finished _ _ _ Hr. rewrite Hv in Hpath.
  have Hfn : st_fntbl (final r) = echo_table := path_table _ _ _ _ Hpath.
  have Hstate : final r = echo_end_state k.
  { destruct (final r) as [h t]. cbn in Hhs,Hfn. by subst. }
  by rewrite Hstate in Hpath.
Qed.

Local Open Scope nat_scope.

Definition echo_returns n k :=
  stack_terminates example_program (Dispatching 13 [15;11] [])
    (((hook_start,[]),echo_start_state n),None) (Returned 11) ((hook_start,[]),echo_end_state k).

Lemma reach_caller n k :
  (0 < n)%Z -> n ∈ u32 -> reached n k -> echo_returns n k.
Proof.
  intros Hpos Hn Hrun. pose proof (echo_example_safe n Hpos Hn) as Hsafe.
  apply (mixed_count_path handles symbols_here plain_hooks 11 n header_tail
    (echo_start_state n) Hsafe).
  split.
  { apply (proj2 (call_termination _ _ _ _ _ _)).
    apply (proj2 (stack_echo_call plain_hooks 11 hook_start _ _)). split; reflexivity. }
  split; first reflexivity. pose proof (reached_path n k Hrun) as Hpath.
  split; first exact Hpath. exact (native_path_result _ _ _ _ _ Hsafe Hpath).
Qed.

(* Existence and safety use the same initial program and machine.
   Caesium can also take a nonterminating allocation failure step. *)
Definition verified_echo n k extra := counted_call n extra ∧ echo_returns n k.

Theorem echo_one : verified_echo 1 2 [].
Proof.
  split; first exact echo_ordinary.
  apply reach_caller; [done|done|]. vm_compute. split; [|split]; reflexivity.
Qed.

Theorem echo_alias : verified_echo 2 3 [11].
Proof.
  split; first exact echo_aliased.
  apply reach_caller; [done|done|]. vm_compute. split; [|split]; reflexivity.
Qed.

Theorem echo_last_store : verified_echo 4294967294 (max_int u32) [].
Proof.
  split.
  - apply echo_example; first done. vm_compute. intuition congruence.
  - apply reach_caller; [done|done|]. vm_compute. split; [|split]; reflexivity.
Qed.

Theorem echo_saturated_run : verified_echo (max_int u32) (max_int u32) [].
Proof.
  split; first exact echo_saturated.
  apply reach_caller; [done|done|]. vm_compute. split; [|split]; reflexivity.
Qed.

(* The address range can be recycled, but Caesium remembers allocation
   identities after the corresponding stack slots have been freed. *)
Example refuses_retired_ids : succeeded (echo_trial 20 (echo_end_state 2)) = false.
Proof. by vm_compute. Qed.

Example reuses_addresses :
  ∃ v τ, native_path (to_rtexpr echo_expr) (echo_end_state 2) v τ.
Proof. apply (witness_path _ _ (echo_trial 27 (echo_end_state 2))). by vm_compute. Qed.

Example refuses_short_supply :
  succeeded (execute 48 (take 6 (echo_slots 20)) echo_expr (echo_start_state 1)) = false.
Proof. by vm_compute. Qed.
