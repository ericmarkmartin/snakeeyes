From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeSpace NativeCapacity NativeSegment
  NativeExtension NativeReserve NativeTemporary.
From SnakeEyes.CPython Require Import Probe VectorServices DispatchStorage DispatchLookup
  VectorProbe VectorProbeInstance VectorProbePath VectorProbeWitness MaskArithmetic MaskService.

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

(* A fallback call may use temporary memory before a second recorded
   path. Keep all allocation identities in that future path unchanged. *)
Lemma finite_mask_away c σ slot h (blocked : allocs) :
  mask_link c σ -> capacity (entry_state σ h) 1 ->
  ∃ current, mask_run c σ slot h current ∧ current.(hs_heap) = h.(hs_heap) ∧
    ∀ i al, blocked !! i = Some al -> current.(hs_allocs) !! i = h.(hs_allocs) !! i.
Proof.
  intros Hlink (a & Harea). destruct slot as [dest|]; first by exists h.
  unfold mask_run. destruct Hlink as [H|H]; rewrite H; first by exists h.
  destruct (fresh_ids (h.(hs_allocs) ∪ blocked)) as (i & j & Hi & _).
  apply lookup_union_None in Hi as [Hi Hb].
  have Hroom := pointer_room (entry_state σ h) _ _ _ a Harea Hi (proj1 Harea)
    (Z.le_refl a) ltac:(lia).
  exists (retired_word h i a). split.
  - exact (zero_mask_path _ (entry_state σ h) i a H Hroom).
  - split; first done. intros k al Hk. apply lookup_insert_ne. intros ->. by rewrite Hb in Hk.
Qed.

Lemma finite_mask_preserves c σ slot h :
  mask_link c σ -> capacity (entry_state σ h) 1 ->
  ∃ current, mask_run c σ slot h current ∧ current.(hs_heap) = h.(hs_heap).
Proof.
  intros Hlink Hroom.
  destruct (finite_mask_away c σ slot h ∅ Hlink Hroom) as (cur & Hrun & Heq & _).
  by exists cur.
Qed.

Lemma finite_mask c σ slot h :
  mask_link c σ -> capacity (entry_state σ h) 1 ->
  ∃ current, mask_run c σ slot h current.
Proof.
  intros Hlink Hroom.
  destruct (finite_mask_preserves c σ slot h Hlink Hroom) as (cur & Hrun & _).
  by exists cur.
Qed.

Definition probe_base_at s σ := entry_state σ (probe_heap s).

(* Replay the probe on top of arbitrary suspended frames. The
   allocation history changes, but saving the result still leaves
   exactly the same byte range free for the count helper. *)
Lemma replay_probe_reserving s σ cells h future (k : nat) :
  let start := probe_base_at s σ in
  let slot := probe_target s in
  probe_link 192 448 368 464 σ -> mask_link probe_sites σ ->
  (probe_end s).(st_heap).(hs_allocs) ⊆ future.(hs_allocs) ->
  reserve start future (entry_state σ h) (S k) ->
  reserve start future (entry_state σ (function_saved cells slot h)) (S k) ->
  ∃ loaded current,
    lookup_run probe_sites σ probe_object slot h loaded ∧
    mask_run probe_sites σ slot (function_saved cells slot loaded) current ∧
    current.(hs_heap) = (function_saved cells slot h).(hs_heap) ∧
    ∀ i al, future.(hs_allocs) !! i = Some al -> (probe_end s).(st_heap).(hs_allocs) !! i = None ->
      current.(hs_allocs) !! i = None.
Proof.
  intros start slot Hcode Hlink Hsub
    (extra & a & Henter & Hsep & _) (_ & b & _ & _ & _ & Harea).
  have Hheap : h = with_heap start.(st_heap) extra := f_equal st_heap Henter.
  pose (loaded := with_heap (probe_end s).(st_heap) extra).
  have Hroom : capacity (entry_state σ (function_saved cells slot loaded)) 1.
  { apply (capacity_down _ _ (S k)); first lia.
    exists b. rewrite Hheap in Harea. exact Harea. }
  destruct (finite_mask_away _ _ slot _ future.(hs_allocs) Hlink Hroom)
    as (current & Hrun & Hsame & Hfresh).
  exists loaded,current. split; last first.
  { split; first done. split; first by rewrite Hheap. intros i al Hi Hone.
    rewrite (Hfresh i al Hi). apply lookup_union_None.
    exact (conj Hone (proj1 (Hsep i al Hi))). }
  unfold lookup_run. change (lookup_at probe_sites) with 192.
  rewrite (proj1 Hcode) Henter.
  apply (replay_path _ _ _ _ extra (probe_finite_at s σ Hcode)).
  intros i al Hi. apply Hsep. exact (lookup_weaken _ _ _ _ Hi Hsub).
Qed.

Lemma replay_probe_with s σ cells h (k : nat) :
  let start := probe_base_at s σ in
  let future := (probe_end s).(st_heap) in
  let slot := probe_target s in
  probe_link 192 448 368 464 σ -> mask_link probe_sites σ ->
  reserve start future (entry_state σ h) (S k) ->
  reserve start future (entry_state σ (function_saved cells slot h)) (S k) ->
  ∃ loaded current,
    lookup_run probe_sites σ probe_object slot h loaded ∧
    mask_run probe_sites σ slot (function_saved cells slot loaded) current ∧
    current.(hs_heap) = (function_saved cells slot h).(hs_heap).
Proof.
  intros start future slot Hcode Hlink Henter Hsave.
  destruct (replay_probe_reserving s σ cells h future k Hcode Hlink
    (reflexivity _) Henter Hsave) as (loaded & current & Hlookup & Hmask & Heq & _).
  by exists loaded,current.
Qed.

Lemma probe_capacity σ cells h slot current n :
  current.(hs_heap) = (function_saved cells slot h).(hs_heap) ->
  capacity (entry_state σ (dispatcher_heap cells slot h)) n ->
  capacity (entry_state σ (callback_heap cells slot current)) n.
Proof.
  intros Heq. unfold capacity, free_area, dispatcher_heap.
  destruct slot; cbn [entry_state st_heap callback_heap count_saved NativeInitialize.local_update hs_heap];
    by rewrite Heq.
Qed.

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
  intros start future slot Hbefore Hsave.
  have Htable : σ.(st_fntbl) = start.(st_fntbl).
  { destruct Hbefore as (extra & a & Henter & _). exact (f_equal st_fntbl Henter). }
  have Hfn : probe_link 192 448 368 464 σ.
  { unfold probe_link. rewrite Htable. exact (probe_code s). }
  have Hmask : mask_link probe_sites σ by right; rewrite Htable.
  have Heq : probe_base_at s σ = start.
  { unfold probe_base_at, entry_state. by rewrite Htable. }
  rewrite -Heq in Hbefore,Hsave.
  destruct (replay_probe_with s σ cells h 0 Hfn Hmask Hbefore Hsave)
    as (loaded & current & Hget & Hrun & _).
  by exists loaded,current.
Qed.
