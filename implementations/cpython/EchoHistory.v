From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result HookOverride NativeExamples CallStack.
From SnakeEyes.Iris Require Import HookOverride.
From SnakeEyes.Palladium Require Import ExpressionHookOwnership StackWP StackRuns StackCallbacks.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy NativeClosed
  NativeSegment NativeWitness.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy EchoFrames MixedEcho MixedEchoSafety
  EchoInstance EchoPath.

Local Open Scope Z_scope.

Definition retired_heap : heap_state :=
  {| hs_heap := ∅; hs_allocs := foldr (dead_slot 20) ∅ (seq 0 7) |}.

Lemma retired_metadata i a :
  hs_allocs retired_heap !! i = Some a ->
  al_alive a = false ∧ allocation_in_range a.
Proof.
  change ((foldr (dead_slot 20) ∅ [0%nat;1%nat;2%nat;3%nat;4%nat;5%nat;6%nat])
    !! i = Some a -> al_alive a = false ∧ allocation_in_range a).
  cbn [foldr dead_slot].
  repeat (rewrite lookup_insert_Some; intros [[_ <-]|[_ H]]; [done|revert H]).
  by rewrite lookup_empty.
Qed.

Lemma retired_valid : heap_state_invariant retired_heap.
Proof.
  have Hdead i : ¬alloc_id_alive i retired_heap.
  { intros (a & Hlookup & Hlive).
    by rewrite (proj1 (retired_metadata _ _ Hlookup)) in Hlive. }
  split_and!.
  - intros p c H. by rewrite /retired_heap /= lookup_empty in H.
  - intros p c H. by rewrite /retired_heap /= lookup_empty in H.
  - intros i a H. exact (proj2 (retired_metadata _ _ H)).
  - intros i j a b _ _ _ H. by destruct (Hdead i H).
  - intros i a _ H. by destruct (Hdead i H).
Qed.

Lemma second_storage :
  alloc_new_blocks retired_heap HeapAlloc [handle 11] [ref_data 2 header_tail]
    (st_heap (echo_end_state 2)).
Proof.
  eapply AllocNewBlock_cons; last constructor.
  refine (AllocNewBlock retired_heap (handle 11) 14 HeapAlloc (ref_data 2 header_tail) _ _ _ _).
  - done.
  - done.
  - by vm_compute.
  - intros a _. apply lookup_empty.
Qed.

Lemma second_safe :
  adequate (Λ:=c_lang) NotStuck (invoke_c 64 (pair_values NULL_loc (handle 11)))
    (echo_end_state 2) (counted_result (handle 11) 2 header_tail).
Proof.
  have Hlink : echo_link symbols_here 128 144 (echo_end_state 2) := echo_installed 2.
  apply (echo_with_history _ _ _ _ _ _ _ _ _ Hlink retired_valid second_storage);
    [done|done|done|apply header_aligned|done].
Qed.

Definition second_end : state :=
  {| st_heap := {|
      hs_heap := hs_heap (cleaned 3);
      hs_allocs := foldr (dead_slot 27) (hs_allocs (cleaned 3)) (seq 0 7)
    |}; st_fntbl := echo_table |}.

Lemma second_path :
  native_path (to_rtexpr echo_expr) (echo_end_state 2)
    (val_of_loc (handle 11)) second_end.
Proof.
  refine (exact_path _ _ (echo_trial 27 (echo_end_state 2))
    (val_of_loc (handle 11)) second_end _ eq_refl).
  vm_compute. split; [|split]; reflexivity.
Qed.

Local Open Scope nat_scope.

Definition second_call :=
  adequate (Λ:=stack_language example_program) NotStuck (Dispatching 13 [15;11] [])
    (((hook_start,[]),echo_end_state 2),None)
    (echo_observation handles 11 2 header_tail (λ _ _, 0) hook_start [] [11]).

Lemma second_caller_safe : second_call.
Proof.
  apply (counted_echo_safe handles symbols_here plain_hooks 11 2 header_tail (λ _ _, 0)).
  - exact second_safe.
  - apply hook_closed.
  - do 5 (constructor; first by exists hook_object). done.
  - vm_compute. intuition congruence.
Qed.

(* Both calls use the same addresses. The second starts with the
   output heap of the first, and two roots for object 11. It uses
   allocation IDs 27–33 and retains the first seven dead records. *)
Theorem echo_again :
  verified_echo 1 2 [] ∧ second_call ∧
  stack_terminates example_program (Dispatching 13 [15;11] [])
    (((hook_start,[]),echo_end_state 2),None) (Returned 11) ((hook_start,[]),second_end).
Proof.
  split; first exact echo_one. split; first exact second_caller_safe.
  apply (mixed_count_path handles symbols_here plain_hooks 11 2 header_tail
    (echo_end_state 2) second_safe).
  split.
  { apply (proj2 (call_termination _ _ _ _ _ _)).
    apply (proj2 (stack_echo_call plain_hooks 11 hook_start _ _)). split; reflexivity. }
  split; first reflexivity. split; first exact second_path.
  exact (native_path_result _ _ _ _ _ second_safe second_path).
Qed.
