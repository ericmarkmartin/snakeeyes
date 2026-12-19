From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeSpace NativeMachine NativeStart NativeReserve NativeExtension NativeCapacity
  NativeFraming NativeSupplement.
From SnakeEyes.CPython Require Import DispatchHeap VectorProbeInstance VectorProbePath ProbeSpace ProbeReplay ProbeStorage
  DeliveryHeap DeliveryTable DeliveryWitness.

Local Open Scope Z_scope.

(* Reserve both traces before choosing the outer stack frames. *)
Definition notice_ids := foldr notice_dead (∅ : allocs) (seq 0 6).
Definition delivery_future s :=
  {| hs_heap := (probe_heap s).(hs_heap);
     hs_allocs := notice_ids ∪ (probe_end s).(st_heap).(hs_allocs) |}.

Lemma notice_end s :
  (delivery_end s).(st_heap).(hs_allocs) = notice_ids ∪ (delivery_heap s).(hs_allocs).
Proof. unfold notice_ids, delivery_end. cbn [st_heap hs_allocs seq foldr notice_dead].
  by rewrite -!insert_union_l map_empty_union.
Qed.

Lemma notice_footprint i al :
  notice_ids !! i = Some al ->
  60 ≤ i < 66 ∧ 6144 ≤ al.(al_start) ∧ al_end al ≤ 8192.
Proof.
  have Hslots : Forall (λ j, (j < 6)%nat) (seq 0 6).
  { rewrite Forall_forall. intros j Hj. apply elem_of_seq in Hj. lia. }
  unfold notice_ids. induction Hslots as [|j js Hj _ IH]; first by rewrite lookup_empty.
  cbn [foldr notice_dead]. rewrite lookup_insert_Some. intros [[<- <-]|[_ H]].
  - change (60 ≤ 60 + j < 66 ∧ 6144 ≤ 6144 + 16 * j ∧ 6144 + 16 * j + 8 ≤ 8192).
    lia.
  - by apply IH.
Qed.

Lemma probe_history_low s i al :
  (probe_end s).(st_heap).(hs_allocs) !! i = Some al -> i < 60.
Proof.
  intros H. destruct (probe_footprint s i al H) as [[Hb _]|[Hi _]]; last lia.
  unfold probe_heap, probe_base in Hb. cbn [hs_allocs] in Hb.
  rewrite !lookup_insert_Some lookup_empty in Hb.
  destruct Hb as [[<- _]|[_ [[<- _]|[_ Hnil]]]]; try done.
Qed.

Lemma history_retained s :
  (probe_end s).(st_heap).(hs_allocs) ⊆ (delivery_future s).(hs_allocs).
Proof.
  rewrite map_subseteq_spec. intros i al H. cbn [delivery_future hs_allocs].
  rewrite lookup_union_r; first exact H.
  apply eq_None_not_Some. intros [b Hb].
  have Hlow := probe_history_low s _ _ H. have Hhigh := notice_footprint _ _ Hb. lia.
Qed.

Lemma notice_retained s : notice_ids ⊆ (delivery_future s).(hs_allocs).
Proof. apply map_union_subseteq_l. Qed.

Lemma delivery_fresh s i :
  (20 ≤ i < 32 ∨ 60 ≤ i < 66) -> (delivery_heap s).(hs_allocs) !! i = None.
Proof.
  intros Hi. unfold delivery_heap, reader_heap, reader_thread_heap, reader_name_heap,
    reader_tls_heap, probe_heap, probe_base. cbn [hs_allocs].
  repeat (rewrite lookup_insert_ne; last lia). apply lookup_empty.
Qed.

Lemma delivery_live s i al :
  (delivery_heap s).(hs_allocs) !! i = Some al -> al.(al_alive).
Proof.
  unfold delivery_heap, reader_heap, reader_thread_heap, reader_name_heap,
    reader_tls_heap, probe_heap, probe_base. cbn [hs_allocs].
  rewrite !lookup_insert_Some lookup_empty.
  intros H. repeat (destruct H as [[_ <-]|[_ H]]; first done). done.
Qed.

Lemma delivery_room s :
  reserve (probe_base_at s (delivery_table s)) (delivery_future s) (delivery_table s) 9.
Proof.
  apply (reserve_supplement (delivery_table s) (probe_heap s) (delivery_future s) 8192 9
    (delivery_image s)).
  - apply separate_supplement; first apply probe_valid. intros i al H.
    apply lookup_union_Some_raw in H as [H|[_ H]].
    + destruct (notice_footprint _ _ H) as (Hi & Hlo & _).
      right. split; first by apply delivery_fresh; right. intros p Hp.
      eapply (free_above _ _ _ (delivery_valid s) (delivery_below s)). lia.
    + destruct (probe_footprint s _ _ H) as [(Hb & Ha & _)|(Hi & Hlo & _)].
      * left. done.
      * right. split; first by apply delivery_fresh; left. intros p Hp.
        eapply (free_above _ _ _ (delivery_valid s) (delivery_below s)). lia.
  - intros i al H. apply lookup_union_Some_raw in H as [H|[_ H]].
    + exact (proj2 (proj2 (notice_footprint _ _ H))).
    + destruct (probe_footprint s _ _ H) as [(_ & _ & Hle)|(_ & _ & Hle)]; lia.
  - split; first by exists 1024. split; first by vm_compute. split; first by vm_compute.
    intros p Hp. eapply (free_above _ _ _ (delivery_valid s) (delivery_below s)). lia.
Qed.
