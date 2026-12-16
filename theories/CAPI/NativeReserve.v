From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativePair NativeSpace NativeCapacity
  NativeInitialize NativeExtension.

(* Reserve space above the blocks used by a future finite execution.
   Keep those allocation identities fresh even when a block will be
   freed before that execution returns. *)
Definition below (records : allocs) (a : addr) :=
  ∀ i al, records !! i = Some al -> al_end al ≤ a.

Definition reserve (base : state) (future : heap_state) σ n :=
  ∃ extra a, σ = with_caller base extra ∧ separate_from extra future ∧
    below future.(hs_allocs) a ∧ free_area σ a n.

Lemma start_reserve base future a n :
  below future.(hs_allocs) a -> free_area base a n -> reserve base future base n.
Proof.
  intros Hb Ha. exists no_caller,a. rewrite without_caller. split; first done.
  split; [apply empty_separate|done].
Qed.

Lemma below_insert records i al a :
  al_end al ≤ a -> below records a -> below (<[i:=al]> records) a.
Proof.
  intros Hend H j b Hlookup. apply lookup_insert_Some in Hlookup as [[_ ->]|[_ Hb]].
  - done.
  - by eapply H.
Qed.

Lemma allocate_right a v i h extra :
  heap_range_free h a (length v) ->
  heap_alloc a v i (h ∪ extra) = h ∪ heap_alloc a v i extra.
Proof.
  intros Hfree. apply map_eq. intros p. unfold heap_alloc.
  destruct (decide (a ≤ p < a + length v)) as [Hp|Hp].
  - by rewrite (lookup_union_r _ _ _ (Hfree p Hp))
      !(heap_update_lookup_in_range _ _ _ _ _ _ Hp).
  - have Hout : p < a ∨ a + length v ≤ p by lia.
    by rewrite lookup_union !(heap_update_lookup_not_in_range _ _ _ _ _ _ Hout) !lookup_union.
Qed.

Lemma grow_caller h extra future i a v k :
  separate_from extra future -> below future.(hs_allocs) a ->
  future.(hs_allocs) !! i = None ->
  alloc_new_block (with_heap h extra) StackAlloc (slot i a) v k ->
  ∃ added, k = with_heap h added ∧ separate_from added future.
Proof.
  intros Hsep Hbelow Hnew H.
  inversion H as [? ? b ? ? al Heq Hfresh Hrange Hfree]; subst.
  cbn [slot fst] in Heq. injection Heq as <-.
  cbn [slot snd with_heap hs_heap hs_allocs] in Hfree,Hfresh.
  apply lookup_union_None in Hfresh as [Hid _].
  have Hempty : heap_range_free h.(hs_heap) a (length v).
  { intros p Hp. specialize (Hfree p Hp). by apply lookup_union_None in Hfree as [Hempty _]. }
  exists {| hs_heap := heap_alloc a v i extra.(hs_heap);
            hs_allocs := <[i:=al]> extra.(hs_allocs) |}. split.
  - unfold with_heap. cbn [slot snd hs_allocs hs_heap].
    by rewrite (allocate_right _ _ _ _ _ Hempty) insert_union_r.
  - intros j y Hj. destruct (Hsep j y Hj) as [Hj' Hbytes].
    cbn [hs_heap hs_allocs]. split.
    + rewrite lookup_insert_ne; first done. congruence.
    + intros p Hp. specialize (Hbelow _ _ Hj). unfold al_end in Hbelow.
      unfold heap_alloc. rewrite heap_update_lookup_not_in_range; [by apply Hbytes|lia].
Qed.

Lemma grow_pair base extra future a i j self obj k :
  separate_from extra future -> below future.(hs_allocs) a ->
  future.(hs_allocs) !! i = None -> future.(hs_allocs) !! j = None ->
  alloc_new_blocks (with_heap base extra) StackAlloc [slot i a;slot j (a+8)]
    (pair_values self obj) k ->
  ∃ added, k = with_heap base added ∧ separate_from added future.
Proof.
  intros Hsep Hbelow Hi Hj H.
  inversion H as [|? mid ? ? ? ? ? ? Hl Hrest]; subst.
  inversion Hrest as [|? endh ? ? ? ? ? ? Ha Hlast]; subst. inversion Hlast; subst.
  destruct (grow_caller _ _ _ _ _ _ _ Hsep Hbelow Hi Hl) as (more & -> & Hmore).
  eapply grow_caller; [exact Hmore| |exact Hj|exact Ha].
  intros b al Hal. specialize (Hbelow _ _ Hal). lia.
Qed.

(* Both a pair of arguments and one local plus an argument occupy
   two pointer slots. Choose the locations once. The second clause
   applies after the initial write, so only the live values at the
   time the callee starts need to be pointers. *)
Lemma reserve_locations base future σ n :
  reserve base future σ (S n) ->
  ∃ a b, has_layout_loc a (ot_layout PtrOp) ∧ has_layout_loc b (ot_layout PtrOp) ∧
    (∀ x y, ∃ hs, alloc_new_blocks σ.(st_heap) StackAlloc [a;b] (pair_values x y) hs) ∧
    (∀ x y hs, alloc_new_blocks σ.(st_heap) StackAlloc [a;b] (pair_values x y) hs ->
      reserve base future (entry_state σ hs) n).
Proof.
  intros (extra & a & -> & Hsep & Hbelow & Harea).
  pose (σ := with_caller base extra).
  destruct (fresh_ids (σ.(st_heap).(hs_allocs) ∪ future.(hs_allocs)))
    as (i & j & Hi & Hj & Hne).
  apply lookup_union_None in Hi as [Hi Hfi]. apply lookup_union_None in Hj as [Hj Hfj].
  destruct (proj1 Harea) as [d Hd].
  have H1 : room σ i a by eapply pointer_room; [exact Harea|done|exists d;done|lia|lia].
  have H2 : room σ j (a+8) by eapply pointer_room; [exact Harea|done|exists (d+1);lia|lia|lia].
  exists (slot i a),(slot j (a+8)). split; first exact (proj1 (proj2 H1)).
  split; first exact (proj1 (proj2 H2)). split.
  - intros x y. exact (reserve_values x y _ _ _ _ _ H1 H2 Hne (Z.le_refl _)).
  - intros x y hs Halloc.
    destruct (grow_pair _ _ _ _ _ _ _ _ _ Hsep Hbelow Hfi Hfj Halloc)
      as (added & Heq & Hadded).
    exists added,(a+16). split; first by rewrite Heq.
    split; first done. split.
    + intros b al Hal. specialize (Hbelow _ _ Hal). lia.
    + by eapply area_tail.
Qed.

Lemma reserve_arguments base future fn self obj σ n :
  pair_layout fn -> reserve base future σ (S n) ->
  ∃ a b hs, pair_storage fn self obj σ a b hs ∧ reserve base future (entry_state σ hs) n.
Proof.
  intros Hfn H. destruct (reserve_locations _ _ _ _ H) as (a & b & Ha & Hb & Halloc & Hrest).
  destruct (Halloc self obj) as [hs Hs]. exists a,b,hs. split; last by eapply Hrest.
  split; last done. unfold pair_layout in Hfn. rewrite Hfn. by repeat constructor.
Qed.

Lemma reserve_local base future σ n t arg :
  reserve base future σ (S n) ->
  ∃ a l hs, local_pair σ a l arg poison_ptr hs ∧
    reserve base future (entry_state σ (local_update hs l poison_ptr (val_of_loc t))) n.
Proof.
  intros H. destruct (reserve_locations _ _ _ _ H) as (l & a & Hl & Ha & Halloc & Hrest).
  destruct (Halloc t arg) as [hv Hv].
  pose (hs := local_update hv l (val_of_loc t) poison_ptr).
  have Hlocal : local_pair σ a l arg poison_ptr hs.
  { split; first done. split; first done. apply initialize_local; last done.
    unfold poison_ptr. rewrite length_replicate. by rewrite val_of_loc_n_length. }
  exists a,l,hs. split; first done.
  apply (Hrest t arg). by destruct (local_written _ _ _ _ t _ Hlocal) as [_ [_ ?]].
Qed.
