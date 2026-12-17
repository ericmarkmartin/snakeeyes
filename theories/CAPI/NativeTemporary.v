From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeReturn NativeSpace
  NativeCapacity NativeCells NativeBlocks NativeRead NativeRuns NativeClosed NativeReserve
  NativeExtension.

(* A one-word helper can release its slot before the next callback.
   Keep the retired identity, but its address is available again. *)
Definition retired_word h i a :=
  {| hs_heap := h.(hs_heap);
     hs_allocs := <[i := Allocation a 8 false StackAlloc]> h.(hs_allocs) |}.

Lemma temporary_word fn v σ i a :
  fn.(f_args).*2 = [void*] -> length v = 8%nat ->
  room σ i a ->
  let l := slot i a in
  ∃ h, arguments fn [v] σ [l] h ∧ stack_bytes l v 0 h.(hs_heap) ∧
    released (entered_frame fn [l]) (entry_state σ h)
      (entry_state σ (retired_word σ.(st_heap) i a)).
Proof.
  intros Hargs Hv (Hi & Hl & Hrange & Hfree) l.
  have Hlen : length v = ly_size void* by done.
  have Hfree' : heap_range_free σ.(st_heap).(hs_heap) a (length v) by rewrite Hlen.
  pose (h := {| hs_heap := heap_alloc a v i σ.(st_heap).(hs_heap);
                hs_allocs := <[i:=Allocation a (length v) true StackAlloc]>
                  σ.(st_heap).(hs_allocs) |}).
  exists h. split.
  - split; first by rewrite Hargs; constructor.
    econstructor; last constructor. refine (AllocNewBlock σ.(st_heap) l i StackAlloc v _ _ _ _);
      [done|done|change (allocation_in_range (Allocation a (length v) true StackAlloc)); by rewrite Hlen|done].
  - have Hb : stack_bytes l v 0 h.(hs_heap) by apply (allocated_bytes l v i).
    split; first done. split; last done. cbn [entered_frame rf_locs]. rewrite Hargs.
    have Hdrop : ∃ k, free_block h StackAlloc l void* k ∧
      k = retired_word σ.(st_heap) i a.
    { eexists. split.
      - eapply (FreeBlock _ _ i _ _ v); [done| |done|by eapply bytes_lookup].
        cbn [h hs_allocs l slot snd]. rewrite lookup_insert Hlen. by case_decide.
      - unfold retired_word, l, h. cbn [slot fst snd hs_heap hs_allocs].
        rewrite insert_insert -Hlen (free_after_alloc _ _ _ _ Hfree') Hv. by case_decide. }
    destruct Hdrop as (k & Hk & <-). by econstructor; last constructor.
Qed.

Lemma reserve_temporary base future σ n :
  reserve base future σ (S n) ->
  ∃ i a, room σ i a ∧
    reserve base future (entry_state σ (retired_word σ.(st_heap) i a)) (S n).
Proof.
  intros (extra & a & -> & Hsep & Hb & Harea). pose (σ := with_caller base extra).
  destruct (fresh_ids (σ.(st_heap).(hs_allocs) ∪ future.(hs_allocs))) as (i & j & Hi & _).
  apply lookup_union_None in Hi as [Hi Hnew].
  exists i,a. split; first by eapply pointer_room; [exact Harea|done|exact (proj1 Harea)|lia|lia].
  exists (retired_word extra i a),a. split.
  - unfold σ, with_caller, with_heap, entry_state, retired_word.
    cbn [hs_allocs st_heap] in Hi. apply lookup_union_None in Hi as [Hb' _].
    cbn [st_heap hs_heap hs_allocs st_fntbl]. by rewrite insert_union_r.
  - split; last done. intros k al Hk. destruct (Hsep k al Hk) as [Hid Hfree].
    split; last done. cbn [retired_word hs_allocs]. rewrite lookup_insert_ne; first done.
    intros ->. by rewrite Hnew in Hk.
Qed.
