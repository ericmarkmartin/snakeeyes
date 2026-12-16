From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result NativeExamples CallStack.
From SnakeEyes.Palladium Require Import StackWP StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeSpace.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedExecution.
From SnakeEyes.CPython Require Import ReferenceCounts EchoAdequacy EchoInstance EchoPath
  NoArgsSteps NestedBinding NestedCountSafety NestedWitness NestedInstance.

Local Open Scope Z_scope.

(* Keep both generated methods and the complete increment chain.
   Install the wrapper at the public API address. Its two imports
   are the only external C services used by this execution. *)
Definition sites_here := NoArgsSites 160 176 (ProvAlloc (Some 1),512).
Definition selected := Some sites_here.
Definition wrapped_start :=
  {| st_heap := nested_start.(st_heap);
     st_fntbl := <[112 := wrapper sites_here]> echo_table |}.

Lemma wrapped_link : counted_link_at selected handles symbols_here wrapped_start 1 nested_tail.
Proof.
  destruct nested_link as [Hrelay _ _ Ha Hv Hl Hsize]. constructor.
  - unfold wrapped_start. cbn [st_fntbl symbols_here relay_at]. by rewrite lookup_insert_ne.
  - unfold selected, wrapped_start, sites_here, echo_table.
    cbn [st_fntbl symbols_here invoke_at get_at vector_at]. by simplify_map_eq.
  - exists 128,144. unfold echo_link, wrapped_start.
    cbn [st_fntbl symbols_here echo_at increment_at].
    unfold echo_table. by simplify_map_eq.
  - exact Ha.
  - exact Hv.
  - exact Hl.
  - exact Hsize.
Qed.

Definition wrapper_slot (i : nat) := slot (128 + i) (16384 + 16 * i).
Definition frame_plan (i : nat) := (wrapper_slot (2 * i), wrapper_slot (S (2 * i))).
Definition dead_local (i : nat) (m : allocs) :=
  <[128 + i := Allocation (wrapper_slot i).2 bytes_per_addr false StackAlloc]> m.

Local Open Scope nat_scope.

Definition wrapped_program depth fails := chain_program depth fails handles symbols_here selected.

Definition wrapped_safe depth :=
  adequate (Λ:=stack_language (wrapped_program depth false)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),wrapped_start),None)
    (nested_observation depth handles 1 nested_tail []).

Theorem every_wrapper_safe depth : wrapped_safe depth.
Proof. apply counted_chain_safe; first exact wrapped_link. split; first done. by left. Qed.

Definition expected_heap depth (fails : bool) :=
  let h := if fails then nested_start.(st_heap) else (header_state 2 nested_tail).(st_heap) in
  let m := if fails then hs_allocs h else foldr (dead_slot 20) (hs_allocs h) (seq 0 7) in
  let all := seq 0 (2 * (if fails then S (S depth) else S depth)) in
  {| hs_heap := hs_heap h; hs_allocs := foldr dead_local (foldr dead_argument m all) all |}.

Definition finishes depth fails :=
  ∃ τ, stack_terminates (wrapped_program depth fails)
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),wrapped_start),None)
    (nested_result fails) ((tt,[]),τ) ∧ st_heap τ = expected_heap depth fails.

Lemma finish_at depth fails :
  reaches_heap depth fails selected handles symbols_here wrapped_start 1 nested_tail wrapped_link []
    48 (echo_slots 20) relay_plan frame_plan (expected_heap depth fails) ->
  finishes depth fails.
Proof.
  exact (completed_heap depth fails selected handles symbols_here wrapped_start 1 nested_tail
    wrapped_link [] 48 (echo_slots 20) relay_plan frame_plan (expected_heap depth fails)).
Qed.

Example one_wrapper : finishes 0 false.
Proof. apply finish_at. vm_compute. reflexivity. Qed.

Example wrapper_error : finishes 0 true.
Proof. apply finish_at. vm_compute. reflexivity. Qed.

Example four_wrappers : finishes 3 false.
Proof. apply finish_at. vm_compute. reflexivity. Qed.

Example many_wrappers : finishes 20 false.
Proof. apply finish_at. vm_compute. reflexivity. Qed.

Example many_wrappers_raising : finishes 20 true.
Proof. apply finish_at. vm_compute. reflexivity. Qed.

(* A wrapper must allocate its own two slots while the relay's
   parameters are live, even if the call will raise. *)
Example rejects_relay_alias (fails : bool) :
  completes 0 fails selected handles symbols_here wrapped_start 1 nested_tail wrapped_link []
    48 (echo_slots 20) relay_plan relay_plan = false.
Proof. by destruct fails; vm_compute. Qed.

(* Distinct identities cannot justify overlapping the thread state
   with the slot holding the callable. *)
Example rejects_local_alias :
  completes 0 false selected handles symbols_here wrapped_start 1 nested_tail wrapped_link []
    48 (echo_slots 20) relay_plan (λ _, (wrapper_slot 0,slot 129 16384%Z)) = false.
Proof. by vm_compute. Qed.
