From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result CallStack.
From SnakeEyes.Palladium Require Import StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment NativeReserve
  NativeCapacity NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy EchoInstance EchoPath NestedBinding
  NestedAgreement NestedInstance NestedRealization WrappedInstance WrappedRefinement.

Local Open Scope Z_scope.

(* The leaf runs once, below address 8192. The caller chooses fresh
   slots above the leaf at every entry, without evaluating a walk
   whose length depends on the number of Python callbacks. *)
Definition leaf_heap :=
  let h := st_heap (header_state 2 nested_tail) in
  {| hs_heap := hs_heap h;
     hs_allocs := foldr (dead_slot 20) (hs_allocs h) (seq 0 7) |}.

Definition leaf_end σ := {| st_heap := leaf_heap; st_fntbl := σ.(st_fntbl) |}.

Lemma checked_leaf σ :
  exact_execution (echo_trial 20 σ) (val_of_loc (handle 11)) leaf_heap ->
  advances (to_rtexpr echo_expr) σ (of_val (val_of_loc (handle 11))) (leaf_end σ).
Proof. intros H. exact (exact_segment _ _ (echo_trial 20 σ) _ (leaf_end σ) H eq_refl). Qed.

Lemma installed_leaf :
  advances (to_rtexpr echo_expr) wrapped_start (of_val (val_of_loc (handle 11)))
    (leaf_end wrapped_start).
Proof. apply checked_leaf. vm_compute. split; [|split]; reflexivity. Qed.

Lemma imported_leaf :
  advances (to_rtexpr echo_expr) nested_start (of_val (val_of_loc (handle 11)))
    (leaf_end nested_start).
Proof. apply checked_leaf. vm_compute. split; [|split]; reflexivity. Qed.

Lemma leaf_limit : below (hs_allocs leaf_heap) 8192.
Proof.
  unfold leaf_heap, header_state. cbn [st_heap hs_allocs seq foldr dead_slot].
  repeat (apply below_insert; first by vm_compute).
  intros i al. by rewrite lookup_empty.
Qed.

Lemma reserve_at_start σ (k : nat) :
  σ.(st_heap) = nested_start.(st_heap) ->
  8192 + 16 * k ≤ max_alloc_end -> reserve σ leaf_heap σ k.
Proof.
  intros Hheap Hbound. apply (start_reserve _ _ 8192); first apply leaf_limit.
  split; first by exists 1024. split; first done. split; first done.
  intros p Hp. rewrite Hheap. unfold nested_start, header_state.
  cbn [st_heap hs_heap]. unfold heap_alloc.
  rewrite heap_update_lookup_not_in_range; first apply lookup_empty.
  change (p < 1200 ∨ 1200 + 16 ≤ p). lia.
Qed.

Local Open Scope nat_scope.

Definition fits_stack site depth fails :=
  (8192 + 16 * stack_pairs site depth fails ≤ max_alloc_end)%Z.

Definition same_exits site start depth fails log :=
  ∀ r, source_run depth fails r <->
    ∃ τ, stack_terminates (chain_program depth fails handles symbols_here site)
      (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None) r ((tt,log),τ).

Theorem stack_agreement site start depth fails log :
  counted_link_at site handles symbols_here start 1 nested_tail ->
  start.(st_heap) = nested_start.(st_heap) ->
  (fails = false -> advances (to_rtexpr echo_expr) start (of_val (val_of_loc (handle 11)))
    (leaf_end start)) ->
  fits_stack site depth fails ->
  same_exits site start depth fails log.
Proof.
  intros Hlink Hheap Hleaf Hroom.
  have Hsafe : chain_safe site depth fails handles symbols_here start 1 nested_tail log.
  { apply safety; first exact Hlink. split; first done. by left. }
  intros r. split.
  - intros Hr. apply source_exact in Hr as ->.
    destruct (realizes_chain depth fails site handles symbols_here start 1 nested_tail Hlink
      log (leaf_end start) Hleaf (reserve_at_start _ _ Hheap Hroom)) as (τ & Hlow & _).
    by exists τ.
  - intros [τ Hlow]. exact (proj1 (projection _ _ _ _ _ _ _ _ _ _ _ Hsafe Hlow)).
Qed.

(* A wrapper costs one more pointer pair per relay. The exceptional
   path reaches an additional relay before it gets the missing-call
   result. The abstract stack has no such machine-space condition. *)
Theorem installed_agreement depth fails log :
  fits_stack selected depth fails -> same_exits selected wrapped_start depth fails log.
Proof. exact (stack_agreement _ _ _ _ _ wrapped_link eq_refl (λ _, installed_leaf)). Qed.

Theorem imported_agreement depth fails log :
  fits_stack None depth fails -> same_exits None nested_start depth fails log.
Proof. exact (stack_agreement _ _ _ _ _ nested_link eq_refl (λ _, imported_leaf)). Qed.

Example many_calls (fails : bool) :
  same_exits selected wrapped_start 1000 fails [].
Proof. apply installed_agreement. by destruct fails; vm_compute. Qed.
