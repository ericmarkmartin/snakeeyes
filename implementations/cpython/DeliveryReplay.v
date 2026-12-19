From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects ExceptionDelivery.
From SnakeEyes.Palladium Require Import DeliveredRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeInitialize NativeFraming NativeSpace
  NativeCapacity NativeReserve NativeReplay NativeDelivery NativeExtension NativeSupplement.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks.
From SnakeEyes.CPython Require Import DispatchHeap DispatchStorage ProbeReplay VectorProbeInstance
  VectorProbePath DeliveryHeap DeliveryTable DeliveryProgram DeliveryWitness DeliverySpace.

Local Open Scope Z_scope.

Lemma notice_fresh_after_probe s current :
  (∀ i al, (delivery_future s).(hs_allocs) !! i = Some al ->
     (probe_end s).(st_heap).(hs_allocs) !! i = None -> current.(hs_allocs) !! i = None) ->
  ∀ i al, notice_ids !! i = Some al -> current.(hs_allocs) !! i = None.
Proof.
  intros H i al Hi. apply (H i al (lookup_weaken _ _ _ _ Hi (notice_retained s))).
  apply eq_None_not_Some. intros [b Hb].
  have Hlow := probe_history_low s _ _ Hb. have Hhigh := notice_footprint _ _ Hi. lia.
Qed.

Lemma notice_below s a :
  below (delivery_future s).(hs_allocs) a -> below (delivery_end s).(st_heap).(hs_allocs) a.
Proof.
  intros H i al. rewrite notice_end lookup_union_Some_raw. intros [Hi|[_ Hi]].
  - apply (H i). exact (lookup_weaken _ _ _ _ Hi (notice_retained s)).
  - have Hlo := delivery_below s _ _ Hi.
    have Hfirst : notice_ids !! 60 = Some (Allocation 6144 8 false StackAlloc) by done.
    have Hb := H _ _ (lookup_weaken _ _ _ _ Hfirst (notice_retained s)).
    change (6144 + 8 ≤ a) in Hb. lia.
Qed.

Lemma notice_accessible s extra :
  separate_from extra (delivery_future s) ->
  ∀ i al, notice_ids !! i = Some al ->
    heap_range_free (with_heap (probe_heap s) extra).(hs_heap) al.(al_start) al.(al_len).
Proof.
  intros Hsep i al Hi p Hp. apply lookup_union_None. split.
  - have Hhigh := proj1 (proj2 (notice_footprint _ _ Hi)).
    have Hlow : below (probe_heap s).(hs_allocs) 4096.
    { intros j b Hj. apply (delivery_below s j).
      exact (lookup_weaken _ _ _ _ Hj (proj1 (proj2 (delivery_image s)))). }
    apply (free_above _ _ p (probe_valid s) Hlow). lia.
  - exact (proj2 (Hsep i al (lookup_weaken _ _ _ _ Hi (notice_retained s))) p Hp).
Qed.

(* A completed lookup and count mask have retired a number of
   allocations. The callback has exactly the old dispatcher bytes,
   and the six setter identities are still unused. Its reservation
   can therefore be based on the full thread image. *)
Lemma reserve_notice s σ cells h slot current n :
  let entered := entry_state σ (dispatcher_heap cells slot h) in
  let mid := entry_state σ (callback_heap cells slot current) in
  σ.(st_fntbl) = (delivery_table s).(st_fntbl) ->
  reserve (probe_base_at s σ) (delivery_future s) entered n ->
  current.(hs_heap) = (function_saved cells slot h).(hs_heap) ->
  (∀ i al, notice_ids !! i = Some al -> current.(hs_allocs) !! i = None) ->
  extends_heap (delivery_heap s) mid.(st_heap) ->
  reserve (delivery_table s) (delivery_end s).(st_heap) mid n.
Proof.
  intros entered mid Hft (extra & a & Henter & Hsep & Hb & Harea) Heq Hids Hg.
  have Htable : entry_state mid (delivery_heap s) = delivery_table s.
  { unfold mid, entry_state. cbn [st_fntbl]. by rewrite Hft. }
  have Hbytes : mid.(st_heap).(hs_heap) = entered.(st_heap).(hs_heap).
  { unfold mid, entered, dispatcher_heap. destruct slot;
      cbn [entry_state st_heap callback_heap count_saved local_update hs_heap]; by rewrite Heq. }
  rewrite -Htable.
  apply (reserve_supplement mid (delivery_heap s) (delivery_end s).(st_heap) a n Hg).
  - apply separate_supplement; first apply delivery_valid. intros i al.
    rewrite notice_end lookup_union_Some_raw. intros [Hi|[_ Hi]].
    + right. split.
      * unfold mid. destruct slot; exact (Hids i al Hi).
      * unfold heap_range_free. rewrite Hbytes Henter.
        exact (notice_accessible s extra Hsep i al Hi).
    + left. split; first exact Hi. exact (delivery_live s _ _ Hi).
  - by apply notice_below.
  - unfold free_area. by rewrite Hbytes.
Qed.

Local Open Scope nat_scope.

Lemma reach_reply s r (w : observed) mid :
  reader_case r -> reserve (delivery_table s) (delivery_end s).(st_heap) mid 3 ->
  ∃ τ, delivered_exit setter_delivery r (w,mid) (w,τ) ∧ capacity τ 3.
Proof.
  intros [->| ->] H.
  - exists mid. split; first done. destruct H as (_ & a & _ & _ & _ & Hfree). by exists a.
  - destruct (replay_reserved (deliver_error 7) (delivery_table s) VOID (delivery_end s)
      (delivery_end s).(st_heap) mid 3 (delivery_valid s) (delivery_path_seven s)
      (reflexivity _) H) as (τ & Hpath & Hroom).
    exists τ. split; last done. exact (delivery_from_path deliver_error w _ _ _ _ Hpath).
Qed.
