From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeCells NativeLend NativeAdequacy
  NativeFields NativeFieldUpdate NativeReserve.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy NestedInstance WrappedInstance
  ExceptionCode NoArgsSteps VectorServices DispatchHeap DispatchInstance ThreadInstance PendingFields.

Local Open Scope Z_scope.

(* The pending exception is object 7 in the Python graph. It and
   object 11 both have type zero. Thread state is a separate block
   below the TLS pointer at 832. Its untouched bytes remain poison. *)
Definition fault_base :=
  {| hs_heap := heap_alloc 1136 (ref_data 1 nested_tail) 10 tls_base.(hs_heap);
     hs_allocs := <[10 := Allocation 1136 16 true HeapAlloc]> tls_base.(hs_allocs) |}.

Lemma fault_allocation :
  alloc_new_block tls_base HeapAlloc (handle 7) (ref_data 1 nested_tail) fault_base.
Proof.
  refine (AllocNewBlock tls_base (handle 7) 10 HeapAlloc (ref_data 1 nested_tail) _ _ _ _).
  - done.
  - done.
  - done.
  - intros p [Hp _]. apply (free_above _ 1136 _ (prior_valid _ tls_prior)); last done.
    unfold tls_base, class_header. cbn [hs_allocs]. repeat (apply below_insert; first done).
    intros i al. by rewrite lookup_empty.
Qed.

Lemma fault_valid : heap_state_invariant fault_base.
Proof. exact (alloc_new_block_invariant _ _ _ _ _ fault_allocation (prior_valid _ tls_prior)). Qed.

Lemma fault_type :
  heap_state_loc_in_bounds (handle 7) 0 fault_base ∧
  pointer_field fault_base (type_cell (handle 7)) (handle 0).
Proof.
  split.
  - exists 10,(Allocation 1136 16 true HeapAlloc). by vm_compute; repeat split.
  - split.
    + unfold has_layout_loc, aligned_to. case_match; last done. by exists 143.
    + split.
      * exists 10,(Allocation 1136 16 true HeapAlloc). by vm_compute; repeat split.
      * exact (allocated_field _ _ HeapAlloc _ (i2v 1 u32 ++ i2v 0 u32) (val_of_loc (handle 0)) []
          (prior_valid _ tls_prior) ltac:(discriminate) fault_allocation).
Qed.

Definition thread_prefix : val := replicate 112 MPoison.
Definition thread_suffix : val := replicate 192 MPoison.
Definition thread_bytes := (thread_prefix ++ val_of_loc NULL_loc ++ thread_suffix)%list.
Definition thread_base :=
  {| hs_heap := heap_alloc 512 thread_bytes 1 fault_base.(hs_heap);
     hs_allocs := <[1 := Allocation 512 312 true HeapAlloc]> fault_base.(hs_allocs) |}.

Lemma thread_allocation :
  alloc_new_block fault_base HeapAlloc (dispatch_thread dispatch_sites) thread_bytes thread_base.
Proof.
  refine (AllocNewBlock fault_base (dispatch_thread dispatch_sites) 1 HeapAlloc thread_bytes _ _ _ _).
  - done.
  - done.
  - done.
  - intros p Hp. change (512 ≤ p < 512 + 312) in Hp.
    unfold fault_base, tls_base, class_header. cbn [hs_heap]. unfold heap_alloc.
    rewrite !heap_update_lookup_not_in_range; first apply lookup_empty.
    all: left; lia.
Qed.

Lemma thread_prior : prior_storage thread_base.
Proof.
  constructor.
  - exact (alloc_new_block_invariant _ _ _ _ _ thread_allocation fault_valid).
  - apply below_insert; first done. apply below_insert; first done. exact (prior_below _ tls_prior).
  - done.
Qed.

Definition full_heap := argument_heap thread_base 1.

Lemma live_blocks :
  alloc_new_blocks fault_base HeapAlloc [dispatch_thread dispatch_sites; handle 11]
    [thread_bytes;ref_data 1 nested_tail] full_heap.
Proof. econstructor; [exact thread_allocation|apply argument_allocation,thread_prior]. Qed.

Lemma thread_clear : pending_fields handles dispatch_sites None thread_base.
Proof.
  split; last done. split.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 78.
  - split.
    + exists 1,(Allocation 512 312 true HeapAlloc). by vm_compute; repeat split.
    + exact (allocated_field _ _ HeapAlloc _ thread_prefix (val_of_loc NULL_loc) thread_suffix
        fault_valid ltac:(discriminate) thread_allocation).
Qed.

Lemma tls_root : stack_bytes tls_here tls_bytes 0 fault_base.(hs_heap).
Proof.
  have Hfault : alloc_new_blocks tls_base HeapAlloc [handle 7] [ref_data 1 nested_tail] fault_base.
  { econstructor; [exact fault_allocation|constructor]. }
  refine (kept_bytes _ _ _ _ _ (allocating_cells _ _ _ _ _ Hfault) _).
  exact (allocated_bytes tls_here tls_bytes 2 class_header.(hs_heap) eq_refl).
Qed.

Lemma tls_kept : stack_bytes tls_here tls_bytes 0 full_heap.(hs_heap).
Proof. exact (kept_bytes _ _ _ _ _ (allocating_cells _ _ _ _ _ live_blocks) tls_root). Qed.
