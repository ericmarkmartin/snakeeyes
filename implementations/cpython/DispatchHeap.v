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

(* Callers may install other storage below object 11. Its bounds
   make the object allocation and the stack reservation independent
   of the number and layout of the preceding blocks. *)
Record prior_storage (base : heap_state) : Prop := {
  prior_valid : heap_state_invariant base;
  prior_below : below base.(hs_allocs) 1200;
  prior_fresh : base.(hs_allocs) !! 14 = None
}.

Lemma class_prior linked : prior_storage (class_base linked).
Proof.
  constructor; first apply class_valid.
  - destruct linked.
    + apply below_insert; first done. intros i al. by rewrite lookup_empty.
    + intros i al. by rewrite lookup_empty.
  - by destruct linked; vm_compute.
Qed.

Definition argument_heap (base : heap_state) n :=
  {| hs_heap := heap_alloc 1200 (ref_data n nested_tail) 14 base.(hs_heap);
     hs_allocs := <[14 := Allocation 1200 16 true HeapAlloc]> base.(hs_allocs) |}.
Definition vector_heap linked := argument_heap (class_base linked).

Lemma free_above h a p :
  heap_state_invariant h -> below h.(hs_allocs) a -> a ≤ p -> h.(hs_heap) !! p = None.
Proof.
  intros [Hinv _] Hb Ha. destruct (h.(hs_heap) !! p) as [c|] eqn:Hc; last done.
  destruct (Hinv _ _ Hc) as (al & Hi & Hrange). specialize (Hb _ _ Hi).
  change (al_start al ≤ p < al_end al) in Hrange. lia.
Qed.

Lemma argument_allocation base :
  prior_storage base ->
  alloc_new_blocks base HeapAlloc [handle 11] [ref_data 1 nested_tail] (argument_heap base 1).
Proof.
  intros [Hv Hb Hi]. eapply AllocNewBlock_cons; last constructor.
  refine (AllocNewBlock base (handle 11) 14 HeapAlloc (ref_data 1 nested_tail)
    _ Hi _ _).
  - done.
  - by vm_compute.
  - intros p [Hp _]. by apply (free_above _ _ _ Hv Hb).
Qed.

Lemma vector_allocation linked :
  alloc_new_blocks (class_base linked) HeapAlloc [handle 11] [ref_data 1 nested_tail]
    (vector_heap linked 1).
Proof. apply argument_allocation, class_prior. Qed.

Lemma class_present : valid_ptr (handle 0) (vector_heap true 1).
Proof.
  pose (al := Allocation 1024 16 true HeapAlloc).
  split.
  - exists 3. split; first done. exists al. by vm_compute.
  - exists 3,al. by vm_compute; repeat split.
Qed.

Definition argument_result base :=
  let h := argument_heap base 2 in
  {| hs_heap := hs_heap h;
     hs_allocs := foldr (dead_slot 20) (hs_allocs h) (seq 0 7) |}.
Definition vector_result linked := argument_result (class_base linked).
Definition vector_end linked σ :=
  {| st_heap := vector_result linked; st_fntbl := σ.(st_fntbl) |}.

Lemma argument_limit base :
  prior_storage base -> below (hs_allocs (argument_result base)) 8192.
Proof.
  intros [_ Hb _]. unfold argument_result, argument_heap.
  cbn [hs_allocs seq foldr dead_slot].
  repeat (apply below_insert; first by vm_compute).
  intros i al Hi. specialize (Hb _ _ Hi). lia.
Qed.

Lemma vector_limit linked : below (hs_allocs (vector_result linked)) 8192.
Proof. apply argument_limit, class_prior. Qed.

Lemma argument_space base σ (k : nat) :
  prior_storage base -> σ.(st_heap) = argument_heap base 1 ->
  8192 + 16 * k ≤ max_alloc_end -> free_area σ 8192 k.
Proof.
  intros Hbase Hheap Hbound.
  split; first by exists 1024. split; first done. split; first done.
  intros p Hp. rewrite Hheap. unfold argument_heap. cbn [hs_heap]. unfold heap_alloc.
  rewrite heap_update_lookup_not_in_range; last (change (p < 1200 ∨ 1200 + 16 ≤ p); lia).
  apply (free_above _ _ _ (prior_valid _ Hbase) (prior_below _ Hbase)). lia.
Qed.

Lemma argument_reserve base σ (k : nat) :
  prior_storage base -> σ.(st_heap) = argument_heap base 1 ->
  8192 + 16 * k ≤ max_alloc_end -> reserve σ (argument_result base) σ k.
Proof.
  intros Hbase Hheap Hbound. apply (start_reserve _ _ 8192); first by apply argument_limit.
  exact (argument_space _ _ _ Hbase Hheap Hbound).
Qed.

Lemma vector_reserve linked σ (k : nat) :
  σ.(st_heap) = vector_heap linked 1 ->
  8192 + 16 * k ≤ max_alloc_end -> reserve σ (vector_result linked) σ k.
Proof. apply argument_reserve, class_prior. Qed.
