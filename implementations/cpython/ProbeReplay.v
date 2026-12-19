From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeSpace NativeCapacity NativeSegment
  NativeExtension NativeReserve NativeTemporary.
From SnakeEyes.CPython Require Import Probe VectorServices DispatchStorage DispatchLookup
  VectorProbeInstance VectorProbePath VectorProbeWitness MaskArithmetic MaskService.

(* Reserve twelve outer words above the receiver, the class and
   every temporary used by the finite lookup, plus a pair for the
   optional argument-count mask. *)
Lemma probe_space s :
  reserve (probe_start s) (probe_end s).(st_heap) (probe_start s) 7.
Proof.
  apply (start_reserve _ _ 8192).
  - destruct s; unfold probe_end, probe_slots, probe_heap, probe_base;
      cbn [st_heap hs_allocs seq foldr probe_dead];
      repeat (apply below_insert; first by vm_compute);
      intros i a; by rewrite lookup_empty.
  - split; first by exists 1024. split; first by vm_compute.
    split; first by vm_compute. intros p Hp.
    unfold probe_start, probe_heap, probe_base. cbn [st_heap hs_heap].
    have Hclass : length (probe_descriptor s) = 416%nat by destruct s; vm_compute.
    have Hobj : (length (probe_instance s) ≤ 56)%nat by destruct s; vm_compute; lia.
    unfold heap_alloc. rewrite heap_update_lookup_not_in_range; last lia.
    rewrite heap_update_lookup_not_in_range; [apply lookup_empty|lia].
Qed.

Lemma finite_mask c σ slot h :
  mask_link c σ -> capacity (entry_state σ h) 1 ->
  ∃ current, mask_run c σ slot h current.
Proof.
  intros Hlink (a & Harea). destruct slot as [dest|]; first by exists h.
  unfold mask_run. destruct Hlink as [H|H]; rewrite H; first by exists h.
  destruct (fresh_ids h.(hs_allocs)) as (i & j & Hi & _).
  have Hroom := pointer_room (entry_state σ h) _ _ _ a Harea Hi (proj1 Harea)
    (Z.le_refl a) ltac:(lia).
  exists (retired_word h i a).
  exact (zero_mask_path _ (entry_state σ h) i a H Hroom).
Qed.

(* Replay the probe on top of arbitrary suspended frames. The
   allocation history changes, but saving the result still leaves
   exactly the same byte range free for the count helper. *)
Lemma replay_probe s σ cells h :
  let start := probe_start s in
  let future := (probe_end s).(st_heap) in
  let slot := probe_target s in
  reserve start future (entry_state σ h) 1 ->
  reserve start future (entry_state σ (function_saved cells slot h)) 1 ->
  ∃ loaded current,
    lookup_run probe_sites σ probe_object slot h loaded ∧
    mask_run probe_sites σ slot (function_saved cells slot loaded) current.
Proof.
  intros start future slot (extra & a & Henter & Hsep & _) (_ & b & _ & _ & _ & Harea).
  have Htable : σ.(st_fntbl) = start.(st_fntbl) := f_equal st_fntbl Henter.
  have Hheap : h = with_heap start.(st_heap) extra := f_equal st_heap Henter.
  pose (loaded := with_heap future extra).
  have Hlink : mask_link probe_sites σ by right; rewrite Htable.
  have Hroom : capacity (entry_state σ (function_saved cells slot loaded)) 1.
  { exists b. rewrite Hheap in Harea. exact Harea. }
  destruct (finite_mask _ _ slot _ Hlink Hroom) as (current & Hrun).
  exists loaded,current. split; last done.
  unfold lookup_run. rewrite Htable Henter.
  have Hexit : entry_state σ loaded = with_caller (probe_end s) extra.
  { unfold entry_state, with_caller. by rewrite Htable. }
  rewrite Hexit. exact (replay_path _ _ _ _ extra (probe_finite s) Hsep).
Qed.
