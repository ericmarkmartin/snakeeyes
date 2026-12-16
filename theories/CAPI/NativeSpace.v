From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativeReturn NativePair.

(* Existence of terminating calls needs actual available storage.
   No such hypothesis is used for inversion of completed calls. *)
Definition slot (i : alloc_id) (a : addr) : loc := (ProvAlloc (Some i),a).
Definition room (σ : state) i a :=
  σ.(st_heap).(hs_allocs) !! i = None ∧
  has_layout_loc (slot i a) (ot_layout PtrOp) ∧
  allocation_in_range (Allocation a (ly_size (ot_layout PtrOp)) true StackAlloc) ∧
  heap_range_free σ.(st_heap).(hs_heap) a (ly_size (ot_layout PtrOp)).

Definition room_for_pair σ :=
  ∃ i a j b, room σ i a ∧ room σ j b ∧ i ≠ j ∧ a + ly_size (ot_layout PtrOp) ≤ b.

Lemma reserve_values self obj σ i a j b :
  room σ i a -> room σ j b -> i ≠ j -> a + ly_size (ot_layout PtrOp) ≤ b ->
  ∃ hs, alloc_new_blocks σ.(st_heap) StackAlloc [slot i a;slot j b] (pair_values self obj) hs.
Proof.
  intros (Hi & Ha & Hr & Hfree) (Hj & Hb & Hs & Hmore) Hne Hsep.
  have Hlen (p : loc) : length (val_of_loc p) = ly_size (ot_layout PtrOp)
    by apply val_of_loc_n_length.
  eexists. unfold pair_values. econstructor.
  - eapply (AllocNewBlock _ _ i); [done|done| |]; cbn [slot fst snd]; by rewrite Hlen.
  - econstructor; last constructor.
    eapply (AllocNewBlock _ _ j); first done.
    + cbn [hs_allocs]. by rewrite lookup_insert_ne.
    + cbn [slot fst snd]. by rewrite Hlen.
    + cbn [slot fst snd hs_heap]. rewrite Hlen. intros p Hp. unfold heap_alloc.
      rewrite heap_update_lookup_not_in_range; first by apply Hmore.
      rewrite Hlen. lia.
Qed.

Lemma reserve_at fn self obj σ i a j b :
  pair_layout fn ->
  room σ i a -> room σ j b -> i ≠ j -> a + ly_size (ot_layout PtrOp) ≤ b ->
  ∃ hs, pair_storage fn self obj σ (slot i a) (slot j b) hs.
Proof.
  intros Hfn Hi Hj Hne Hsep.
  destruct (reserve_values self obj _ _ _ _ _ Hi Hj Hne Hsep) as [hs Halloc].
  exists hs. split; last done. unfold pair_layout in Hfn. rewrite Hfn.
  destruct Hi as [_ [H1 _]], Hj as [_ [H2 _]]. by repeat constructor.
Qed.

Lemma reserve_pair fn self obj σ :
  pair_layout fn -> room_for_pair σ ->
  ∃ a b hs, pair_storage fn self obj σ a b hs.
Proof.
  intros Hfn (i & a & j & b & Ha & Hb & Hne & Hsep).
  exists (slot i a),(slot j b). by apply reserve_at.
Qed.

Lemma private_pair fn self obj σ :
  pair_layout fn -> room_for_pair σ ->
  ∃ a b hs τ, pair_storage fn self obj σ a b hs ∧
    released (pair_frame fn a b) (entry_state σ hs) τ.
Proof.
  intros Hfn Hroom. destruct (reserve_pair _ self obj _ Hfn Hroom) as (a & b & hs & H).
  destruct (release_pair _ _ _ _ _ _ _ Hfn H) as (τ & Hτ & _). by exists a,b,hs,τ.
Qed.

Lemma private_pair_valid fn self obj σ a b hs τ :
  heap_state_invariant σ.(st_heap) ->
  pair_storage fn self obj σ a b hs ->
  released (pair_frame fn a b) (entry_state σ hs) τ ->
  heap_state_invariant τ.(st_heap).
Proof.
  intros H [_ Ha] [Hf _]. eapply free_blocks_invariant; first exact Hf.
  by eapply alloc_new_blocks_invariant.
Qed.
