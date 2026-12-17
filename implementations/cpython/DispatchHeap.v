From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeReserve
  NativeCapacity NativeSegment.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy EchoPath NestedInstance.

Local Open Scope Z_scope.

(* The exception class is object zero in the nested registry. The
   checker only compares its address with NULL. Materialize a live
   header to justify that operation when linking this C body. *)
Definition class_header :=
  {| hs_heap := heap_alloc 1024 (ref_data 1 nested_tail) 3 ∅;
     hs_allocs := <[3 := Allocation 1024 16 true HeapAlloc]> ∅ |}.
Definition class_base (linked : bool) := if linked then class_header else vacant_heap.

Lemma class_valid linked : heap_state_invariant (class_base linked).
Proof.
  destruct linked; last apply vacant_valid.
  refine (alloc_new_block_invariant _ _ _ _ _ _ vacant_valid).
  refine (AllocNewBlock vacant_heap (handle 0) 3 HeapAlloc (ref_data 1 nested_tail) _ _ _ _).
  - done.
  - apply lookup_empty.
  - by vm_compute.
  - intros a _. apply lookup_empty.
Qed.

Definition vector_heap linked n :=
  let base := class_base linked in
  {| hs_heap := heap_alloc 1200 (ref_data n nested_tail) 14 base.(hs_heap);
     hs_allocs := <[14 := Allocation 1200 16 true HeapAlloc]> base.(hs_allocs) |}.

Lemma vector_allocation linked :
  alloc_new_blocks (class_base linked) HeapAlloc [handle 11] [ref_data 1 nested_tail]
    (vector_heap linked 1).
Proof.
  eapply AllocNewBlock_cons; last constructor.
  refine (AllocNewBlock (class_base linked) (handle 11) 14 HeapAlloc (ref_data 1 nested_tail)
    _ _ _ _).
  - done.
  - by destruct linked; vm_compute.
  - by vm_compute.
  - intros p Hp. destruct linked; last apply lookup_empty.
    change (1200 ≤ p < 1200 + 16) in Hp.
    unfold class_base, class_header. cbn [hs_heap]. unfold heap_alloc.
    rewrite heap_update_lookup_not_in_range; first apply lookup_empty.
    change (p < 1024 ∨ 1024 + 16 ≤ p). lia.
Qed.

Lemma class_present : valid_ptr (handle 0) (vector_heap true 1).
Proof.
  pose (al := Allocation 1024 16 true HeapAlloc).
  split.
  - exists 3. split; first done. exists al. by vm_compute.
  - exists 3,al. by vm_compute; repeat split.
Qed.

Definition vector_result linked :=
  let h := vector_heap linked 2 in
  {| hs_heap := hs_heap h;
     hs_allocs := foldr (dead_slot 20) (hs_allocs h) (seq 0 7) |}.
Definition vector_end linked σ :=
  {| st_heap := vector_result linked; st_fntbl := σ.(st_fntbl) |}.

Lemma vector_limit linked : below (hs_allocs (vector_result linked)) 8192.
Proof.
  unfold vector_result, vector_heap. cbn [hs_allocs seq foldr dead_slot].
  repeat (apply below_insert; first by vm_compute).
  destruct linked.
  - apply below_insert; first done. intros i al. by rewrite lookup_empty.
  - intros i al. by rewrite lookup_empty.
Qed.

Lemma vector_reserve linked σ (k : nat) :
  σ.(st_heap) = vector_heap linked 1 ->
  8192 + 16 * k ≤ max_alloc_end -> reserve σ (vector_result linked) σ k.
Proof.
  intros Hheap Hbound. apply (start_reserve _ _ 8192); first apply vector_limit.
  split; first by exists 1024. split; first done. split; first done.
  intros p Hp. rewrite Hheap. unfold vector_heap. cbn [hs_heap]. unfold heap_alloc.
  rewrite heap_update_lookup_not_in_range; last (change (p < 1200 ∨ 1200 + 16 ≤ p); lia).
  destruct linked; last apply lookup_empty.
  unfold class_base, class_header. cbn [hs_heap]. unfold heap_alloc.
  rewrite heap_update_lookup_not_in_range; first apply lookup_empty.
  change (p < 1024 ∨ 1024 + 16 ≤ p). lia.
Qed.
