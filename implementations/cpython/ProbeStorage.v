From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace NativeCells NativeLend
  NativeFraming NativeReserve NativeSupplement NativeFields NativeFieldUpdate.
From SnakeEyes.CPython Require Import VectorServices VectorProbeInstance ProbeRelay
  DispatchHeap ThreadStorage PendingFields.

Local Open Scope Z_scope.

(* The TLS cell points to a thread state. A checker that imports
   the pending indicator only needs the thread's identity. The
   physical reader also gets a clear current_exception field. *)
Definition reader_tls := slot 4 832.
Definition reader_word := val_of_loc (dispatch_thread probe_sites).
Definition reader_tls_heap s :=
  {| hs_heap := heap_alloc 832 reader_word 4 (probe_heap s).(hs_heap);
     hs_allocs := <[4 := Allocation 832 8 true GlobalAlloc]> (probe_heap s).(hs_allocs) |}.

(* Object 6 is the name already rooted in the reader's code table.
   The checker needs an addressable pointer but never loads the
   string representation. Leave the entire header uninitialized. *)
Definition reader_name := slot 46 2144.
Definition reader_name_heap s :=
  {| hs_heap := heap_alloc 2144 (replicate 16 MPoison) 46 (reader_tls_heap s).(hs_heap);
     hs_allocs := <[46 := Allocation 2144 16 true HeapAlloc]> (reader_tls_heap s).(hs_allocs) |}.

Definition reader_thread_heap s :=
  {| hs_heap := heap_alloc 512 thread_bytes 1 (reader_name_heap s).(hs_heap);
     hs_allocs := <[1 := Allocation 512 312 true HeapAlloc]> (reader_name_heap s).(hs_allocs) |}.

Definition reader_heap s (physical : bool) :=
  if physical then reader_thread_heap s else reader_name_heap s.

Lemma reader_tls_allocation s :
  alloc_new_block (probe_heap s) GlobalAlloc reader_tls reader_word (reader_tls_heap s).
Proof.
  refine (AllocNewBlock _ reader_tls 4 GlobalAlloc reader_word _ _ _ _); try done.
  intros p Hp. change (832 ≤ p < 832 + 8) in Hp.
  unfold probe_heap, probe_base. cbn [hs_heap]. unfold heap_alloc.
  rewrite !heap_update_lookup_not_in_range; first apply lookup_empty.
  all: left; lia.
Qed.

Lemma reader_tls_extends s : extends_heap (probe_heap s) (reader_tls_heap s).
Proof.
  refine (extends_allocated _ _ _ _ _ _ _ (reader_tls_allocation s)).
  split; first done. split; first done. apply probe_valid.
Qed.

Lemma reader_tls_below s : below (reader_tls_heap s).(hs_allocs) 2144.
Proof.
  apply below_insert; first done. apply below_insert; first done.
  apply below_insert; first by destruct s; vm_compute.
  intros i al. by rewrite lookup_empty.
Qed.

Lemma reader_name_allocation s :
  alloc_new_block (reader_tls_heap s) HeapAlloc reader_name (replicate 16 MPoison) (reader_name_heap s).
Proof.
  refine (AllocNewBlock _ reader_name 46 HeapAlloc (replicate 16 MPoison) _ _ _ _); try done.
  intros p [Hp _]. exact (free_above _ _ _ (proj2 (proj2 (reader_tls_extends s))) (reader_tls_below s) Hp).
Qed.

Lemma reader_name_extends s : extends_heap (probe_heap s) (reader_name_heap s).
Proof. exact (extends_allocated _ _ _ _ _ _ (reader_tls_extends s) (reader_name_allocation s)). Qed.

Lemma reader_thread_allocation s :
  alloc_new_block (reader_name_heap s) HeapAlloc (dispatch_thread probe_sites)
    thread_bytes (reader_thread_heap s).
Proof.
  refine (AllocNewBlock _ (dispatch_thread probe_sites) 1 HeapAlloc thread_bytes _ _ _ _); try done.
  intros p Hp. change (512 ≤ p < 512 + 312) in Hp.
  unfold reader_name_heap, reader_tls_heap, probe_heap, probe_base. cbn [hs_heap].
  unfold heap_alloc. rewrite !heap_update_lookup_not_in_range; first apply lookup_empty.
  all: left; lia.
Qed.

Lemma reader_extends s b : extends_heap (probe_heap s) (reader_heap s b).
Proof.
  destruct b; last apply reader_name_extends.
  exact (extends_allocated _ _ _ _ _ _ (reader_name_extends s) (reader_thread_allocation s)).
Qed.

Lemma reader_below s b : below (reader_heap s b).(hs_allocs) 4096.
Proof.
  have H : below (reader_name_heap s).(hs_allocs) 4096.
  { apply below_insert; first done. intros i al Ha. have H := reader_tls_below s i al Ha. lia. }
  destruct b; last done. apply below_insert; done.
Qed.

Lemma reader_fresh s b i :
  20 ≤ i < 32 -> (reader_heap s b).(hs_allocs) !! i = None.
Proof.
  intros Hi. destruct b; unfold reader_heap, reader_thread_heap, reader_name_heap,
    reader_tls_heap, probe_heap, probe_base; cbn [hs_allocs];
    repeat (rewrite lookup_insert_ne; last lia); apply lookup_empty.
Qed.

Lemma reader_word_live s b : stack_bytes reader_tls reader_word 0 (reader_heap s b).(hs_heap).
Proof.
  have H : alloc_new_blocks (reader_tls_heap s) HeapAlloc
      (if b then [reader_name; dispatch_thread probe_sites] else [reader_name])
      (if b then [replicate 16 MPoison; thread_bytes] else [replicate 16 MPoison])
      (reader_heap s b).
  { destruct b; econstructor; first apply reader_name_allocation.
    - econstructor; [apply reader_thread_allocation|constructor].
    - apply reader_name_allocation.
    - constructor. }
  refine (kept_bytes _ _ _ _ _ (allocating_cells _ _ _ _ _ H) _).
  exact (allocated_bytes reader_tls reader_word 4 (probe_heap s).(hs_heap) eq_refl).
Qed.

Lemma reader_clear s : pending_fields probe_pointers probe_sites None (reader_heap s true).
Proof.
  split; last done. split.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 78.
  - split.
    + exists 1,(Allocation 512 312 true HeapAlloc). by vm_compute; repeat split.
    + exact (allocated_field _ _ HeapAlloc _ thread_prefix (val_of_loc NULL_loc) thread_suffix
        (proj2 (proj2 (reader_name_extends s))) ltac:(discriminate) (reader_thread_allocation s)).
Qed.
