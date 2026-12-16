From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result NativeExamples CallStack.
From SnakeEyes.Palladium Require Import StackWP StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeSpace.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedExecution.
From SnakeEyes.CPython Require Import ReferenceCounts EchoAdequacy EchoInstance EchoPath
  NestedBinding NestedCountSafety NestedWitness.

Local Open Scope Z_scope.

(* The nested registry uses object 0 for its class. As with the
   direct call, only the argument's header is materialized. *)
Definition nested_tail := (i2v 0 u32 ++ val_of_loc (handle 0))%list.
Definition nested_start := header_state 1 nested_tail.

Lemma nested_link : counted_link handles symbols_here nested_start 1 nested_tail.
Proof.
  constructor.
  - unfold nested_start, header_state, echo_table. cbn [st_fntbl symbols_here relay_at].
    by simplify_map_eq.
  - unfold nested_start, header_state, echo_table. cbn [st_fntbl symbols_here invoke_at].
    by simplify_map_eq.
  - exists 128,144. exact (echo_installed 1).
  - exists vacant_heap,HeapAlloc. split; first exact vacant_valid.
    eapply AllocNewBlock_cons; last constructor.
    refine (AllocNewBlock vacant_heap (handle 11) 14 HeapAlloc (ref_data 1 nested_tail) _ _ _ _).
    + done.
    + apply lookup_empty.
    + by vm_compute.
    + intros a _. apply lookup_empty.
  - done.
  - exact header_aligned.
  - done.
Qed.

Definition relay_slot (i : nat) := slot (32 + i) (8192 + 16 * i).
Definition relay_plan (i : nat) := (relay_slot (2 * i), relay_slot (S (2 * i))).
Definition dead_argument (i : nat) (m : allocs) :=
  <[32 + i := Allocation (relay_slot i).2 bytes_per_addr false StackAlloc]> m.

Local Open Scope nat_scope.

Definition nested_end depth :=
  let h := st_heap (header_state 2 nested_tail) in
  {| hs_heap := hs_heap h;
     hs_allocs := foldr dead_argument (foldr (dead_slot 20) (hs_allocs h) (seq 0 7))
                   (seq 0 (2 * S depth)) |}.

Definition run_to_heap depth :=
  reaches_heap depth false None handles symbols_here nested_start 1 nested_tail nested_link []
    48 (echo_slots 20) relay_plan tt (nested_end depth).

Definition nested_safe_at depth :=
  adequate (Λ:=stack_language (nested_methods depth false handles symbols_here)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),nested_start),None)
    (nested_observation depth handles 1 nested_tail []).

Theorem every_depth_safe depth : nested_safe_at depth.
Proof. apply counted_nested_safe; first exact nested_link. split; first done. by left. Qed.

Definition nested_verified_at depth :=
  nested_safe_at depth ∧
  ∃ τ, stack_terminates (nested_methods depth false handles symbols_here)
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),nested_start),None)
    (Returned 11) ((tt,[]),τ) ∧ st_heap τ = nested_end depth.

Lemma verified_at depth : run_to_heap depth -> nested_verified_at depth.
Proof.
  intros H. split; first apply every_depth_safe.
  exact (completed_heap depth false None handles symbols_here nested_start 1 nested_tail nested_link []
    48 (echo_slots 20) relay_plan tt (nested_end depth) H).
Qed.

Example one_relay : nested_verified_at 0.
Proof. apply verified_at. vm_compute. reflexivity. Qed.

Example four_relays : nested_verified_at 3.
Proof. apply verified_at. vm_compute. reflexivity. Qed.

(* Same source depth as the deepest native callback regression. *)
Example twenty_one_relays : nested_verified_at 20.
Proof. apply verified_at. vm_compute. reflexivity. Qed.

(* A live outer slot is still allocated when the inner call starts. *)
Example rejects_shared_slots :
  completes 1 false None handles symbols_here nested_start 1 nested_tail nested_link []
    48 (echo_slots 20) (λ _, relay_plan 0) tt = false.
Proof. by vm_compute. Qed.

(* The relay plan is valid by itself, but not when Echo attempts to
   borrow the same address with an otherwise fresh identity. *)
Example rejects_echo_overlap :
  completes 0 false None handles symbols_here nested_start 1 nested_tail nested_link []
    48 (echo_slots 20) (λ _, (slot 32 4096, slot 33 4112)) tt = false.
Proof. by vm_compute. Qed.
