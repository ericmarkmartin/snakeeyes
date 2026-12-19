From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace NativeReserve NativeCells
  NativeFraming NativeSupplement NativeFields NativeFieldUpdate NativeReclaim NativeLend
  NativeInitialize NativeFrozen.
From SnakeEyes.CPython Require Import VectorServices VectorProbeInstance ProbeRelay
  DispatchHeap ThreadStorage PendingFields ProbeStorage.

Local Open Scope Z_scope.

(* The interpreter hands off an owned reference to object 7, already
   present in the graph. Its header contains the very class pointer
   that the indicator reader will return to the result checker. *)
Definition delivery_error := slot 47 2160.
Definition error_prefix : val := replicate 8 MPoison.
Definition error_header := error_prefix ++ val_of_loc probe_class.
Definition delivery_heap s :=
  {| hs_heap := heap_alloc 2160 error_header 47 (reader_heap s true).(hs_heap);
     hs_allocs := <[47 := Allocation 2160 16 true HeapAlloc]> (reader_heap s true).(hs_allocs) |}.

Definition delivery_cell := indicator_cell probe_sites.
Definition delivery_value := val_of_loc delivery_error.
Definition delivered_heap s :=
  local_update (delivery_heap s) delivery_cell (val_of_loc NULL_loc) delivery_value.

Lemma delivery_allocation s :
  alloc_new_block (reader_heap s true) HeapAlloc delivery_error error_header (delivery_heap s).
Proof.
  have Hb : below (reader_heap s true).(hs_allocs) 2160.
  { apply below_insert; first done. apply below_insert; first done.
    intros i al Ha. have H := reader_tls_below s i al Ha. lia. }
  refine (AllocNewBlock _ delivery_error 47 HeapAlloc error_header _ _ _ _); try done.
  intros p [Hp _]. exact (free_above _ _ _ (proj2 (proj2 (reader_extends s true))) Hb Hp).
Qed.

Lemma delivery_grows s : extends_heap (reader_heap s true) (delivery_heap s).
Proof.
  refine (extends_allocated _ _ _ _ _ _ _ (delivery_allocation s)).
  split; first done. split; first done. exact (proj2 (proj2 (reader_extends s true))).
Qed.

Lemma delivery_image s : extends_heap (probe_heap s) (delivery_heap s).
Proof. exact (extends_allocated _ _ _ _ _ _ (reader_extends s true) (delivery_allocation s)). Qed.

Lemma delivery_valid s : heap_state_invariant (delivery_heap s).
Proof. exact (proj2 (proj2 (delivery_grows s))). Qed.

Lemma delivery_below s : below (delivery_heap s).(hs_allocs) 4096.
Proof. apply below_insert; first done. apply reader_below. Qed.

Lemma delivery_tls s : stack_bytes reader_tls reader_word 0 (delivery_heap s).(hs_heap).
Proof. exact (kept_bytes _ _ _ _ _ (proj1 (delivery_grows s)) (reader_word_live s true)). Qed.

Lemma delivery_clear s :
  field_bytes (delivery_heap s) delivery_cell (val_of_loc NULL_loc).
Proof.
  destruct (delivery_grows s) as (Hcells & Hids & _).
  exact (fields_grow _ _ Hcells Hids _ _ (proj2 (proj2 (proj1 (reader_clear s))))).
Qed.

Lemma delivery_clear_bounds s :
  heap_state_loc_in_bounds delivery_cell (length (val_of_loc NULL_loc)) (delivery_heap s).
Proof. exists 1,(Allocation 512 312 true HeapAlloc). by vm_compute; repeat split. Qed.

Lemma delivery_type s :
  field_bytes (delivery_heap s) (type_cell delivery_error) (val_of_loc probe_class).
Proof.
  exact (allocated_field _ _ HeapAlloc _ error_prefix (val_of_loc probe_class) []
    (proj2 (proj2 (reader_extends s true))) ltac:(discriminate) (delivery_allocation s)).
Qed.

Lemma delivery_header_kept s :
  field_bytes (delivered_heap s) (type_cell delivery_error) (val_of_loc probe_class).
Proof.
  destruct (delivery_type s) as [(i & Hi & Hdata) Hk]. split; last exact Hk.
  exists i. split; first done. intros p Hp.
  change (2168 ≤ p < 2168 + 8) in Hp.
  cbn [delivered_heap local_update hs_heap]. unfold heap_upd.
  have Hout : p < delivery_cell.2 ∨ delivery_cell.2 + 8 ≤ p.
  { right. change (624 + 8 ≤ p). lia. }
  rewrite heap_update_lookup_not_in_range; last exact Hout.
  rewrite heap_update_lookup_not_in_range; last exact Hout.
  exact (Hdata _ Hp).
Qed.

Lemma delivered_indicator s :
  field_bytes (delivered_heap s) delivery_cell delivery_value.
Proof.
  destruct (delivery_clear s) as [(i & Hi & Hdata) Hk]. split; last exact Hk.
  exists i. split; first done. intros p Hp. cbn [delivered_heap local_update hs_heap].
  unfold heap_upd. rewrite heap_update_lookup_in_range; last exact Hp.
  rewrite heap_update_lookup_in_range; last exact Hp.
  by rewrite (Hdata _ Hp).
Qed.

Lemma delivered_pending s :
  pending_fields probe_pointers probe_sites (Some 7%nat) (delivered_heap s).
Proof.
  split.
  - split; first exact (proj1 (proj1 (reader_clear s))). split; last apply delivered_indicator.
    exists 1,(Allocation 512 312 true HeapAlloc). by vm_compute; repeat split.
  - split.
    + exists 47,(Allocation 2160 16 true HeapAlloc). by vm_compute; repeat split.
    + split.
      * unfold has_layout_loc, aligned_to. case_match; last done. by exists 271.
      * split; last apply delivery_header_kept.
        exists 47,(Allocation 2160 16 true HeapAlloc). by vm_compute; repeat split.
Qed.

Lemma delivery_tls_separate s :
  stack_bytes reader_tls reader_word 0
    (cut_frozen (delivery_heap s) delivery_cell (val_of_loc NULL_loc)).(hs_heap).
Proof. apply cut_frozen_preserves; [by left|apply delivery_tls]. Qed.
