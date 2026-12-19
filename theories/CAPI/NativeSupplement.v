From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativeFraming NativeExtension NativeReserve
  NativeCapacity NativeSpace.

(* Remove the known image from an extended heap. The remainder may
   contain both retired records and live storage. When replaying a
   path the only additional separation obligations are for records
   that the path introduces, or old records already retired. *)
Definition supplement (base full : heap_state) : heap_state :=
  {| hs_heap := full.(hs_heap) ∖ base.(hs_heap);
     hs_allocs := full.(hs_allocs) ∖ base.(hs_allocs) |}.

Lemma restore_supplement base full :
  extends_heap base full -> with_heap base (supplement base full) = full.
Proof.
  intros (Hcells & Hids & _). unfold with_heap, supplement. cbn [hs_heap hs_allocs].
  rewrite (map_difference_union _ _ Hcells) (map_difference_union _ _ Hids).
  by destruct full.
Qed.

Lemma separate_supplement base full future :
  heap_state_invariant base ->
  (∀ i al, future.(hs_allocs) !! i = Some al ->
    (base.(hs_allocs) !! i = Some al ∧ al.(al_alive)) ∨
    (full.(hs_allocs) !! i = None ∧ heap_range_free full.(hs_heap) al.(al_start) al.(al_len))) ->
  separate_from (supplement base full) future.
Proof.
  intros (_ & _ & _ & _ & Hlive) H i al Hi.
  cbn [supplement hs_heap hs_allocs]. destruct (H _ _ Hi) as [[Hb Ha]|[Hid Hfree]].
  - split; first by apply lookup_difference_None; right; eexists.
    intros p Hp. apply lookup_difference_None. right.
    apply (Hlive i al Hb); last done. by exists al.
  - split; first by apply lookup_difference_None; left.
    intros p Hp. apply lookup_difference_None. left. by apply Hfree.
Qed.

Lemma reserve_supplement σ base future a n :
  extends_heap base σ.(st_heap) ->
  separate_from (supplement base σ.(st_heap)) future ->
  below future.(hs_allocs) a -> free_area σ a n ->
  reserve (entry_state σ base) future σ n.
Proof.
  intros Hg Hsep Hb Hfree. exists (supplement base σ.(st_heap)),a.
  split; last done. unfold with_caller, entry_state. cbn [st_heap st_fntbl].
  rewrite (restore_supplement _ _ Hg). by destruct σ.
Qed.

Lemma extends_allocated base h k l v t :
  extends_heap base h -> alloc_new_block h k l v t -> extends_heap base t.
Proof.
  intros (Hcells & Hids & Hinv) Ha.
  have Hv := alloc_new_block_invariant _ _ _ _ _ Ha Hinv.
  inversion Ha as [? ? i ? ? al Heq Hfresh Hrange Hfree]; subst.
  split; last split; last done.
  - trans h.(hs_heap). { done. }
    rewrite map_subseteq_spec. intros p c Hc. cbn [hs_heap]. unfold heap_alloc.
    rewrite heap_update_lookup_not_in_range; first done.
    change (p < l.2 ∨ l.2 + length v ≤ p).
    destruct (decide (l.2 ≤ p < l.2 + length v)) as [Hp|]; last lia.
    by rewrite (Hfree _ Hp) in Hc.
  - trans h.(hs_allocs); first done. by apply insert_subseteq.
Qed.
