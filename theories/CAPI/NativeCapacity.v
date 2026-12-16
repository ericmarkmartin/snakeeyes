From stdpp Require Import gmap.
From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativePair NativeSpace NativeHistory.

(* Space for n simultaneously live two-pointer frames on the target
   ABI. The addresses must be available now. Allocation identities
   are chosen afresh even when a later call reuses the same bytes. *)
Definition free_area σ a (n : nat) :=
  (8 | a) ∧ min_alloc_start ≤ a ∧ a + 16 * n ≤ max_alloc_end ∧
  ∀ p, a ≤ p < a + 16 * n -> σ.(st_heap).(hs_heap) !! p = None.
Definition capacity σ n := ∃ a, free_area σ a n.

Lemma capacity_down σ m n :
  (m ≤ n)%nat -> capacity σ n -> capacity σ m.
Proof.
  intros Hle (a & Hdiv & Hmin & Hmax & Hfree). exists a.
  split; first done. split; first done. split; first lia.
  intros p Hp. apply Hfree. lia.
Qed.

Lemma capacity_after σ τ n :
  preserved σ τ -> capacity σ n -> capacity τ n.
Proof.
  intros [_ [Hheap _]]. unfold capacity, free_area. by rewrite Hheap.
Qed.

Lemma fresh_ids (h : allocs) :
  ∃ i j, h !! i = None ∧ h !! j = None ∧ i ≠ j.
Proof.
  pose (i := fresh (dom h : gset alloc_id)).
  pose (j := fresh ({[i]} ∪ dom h : gset alloc_id)).
  have Hi : i ∉ dom h by apply is_fresh.
  have Hj : j ∉ ({[i]} ∪ dom h) by apply is_fresh.
  exists i,j. rewrite -!not_elem_of_dom. set_solver.
Qed.

Lemma pointer_room σ a n i b :
  free_area σ a n -> σ.(st_heap).(hs_allocs) !! i = None ->
  (8 | b) -> a ≤ b -> b + 8 ≤ a + 16 * n ->
  room σ i b.
Proof.
  intros (Ha & Hmin & Hmax & Hfree) Hi Hb Hlow Hhigh.
  split; first done. split.
  - unfold has_layout_loc, aligned_to. case_match; done.
  - split.
    + change (min_alloc_start ≤ b ∧ b + 8 ≤ max_alloc_end). lia.
    + intros p Hp. change (b ≤ p < b + 8) in Hp. apply Hfree. lia.
Qed.

Lemma area_tail self obj σ a i j hs n :
  free_area σ a (S n) ->
  alloc_new_blocks σ.(st_heap) StackAlloc [slot i a; slot j (a+8)] (pair_values self obj) hs ->
  free_area (entry_state σ hs) (a+16) n.
Proof.
  intros ([d Hd] & Hmin & Hmax & Hfree) Halloc.
  split; first (exists (d+2); lia). split; first lia. split; first lia.
  intros p Hp. inversion Halloc as [|? m ? ? ? ? ? ? H1 Hrest]; subst.
  inversion Hrest as [|? t ? ? ? ? ? ? H2 Hend]; subst. inversion Hend; subst.
  inversion H1; subst. inversion H2; subst.
  cbn [slot snd hs_heap st_heap entry_state]. unfold heap_alloc.
  have Hlen (v : loc) : length (val_of_loc v) = 8%nat by reflexivity.
  rewrite !heap_update_lookup_not_in_range; [apply Hfree; lia|rewrite Hlen; lia|rewrite Hlen; lia].
Qed.

Lemma capacity_tail fn self obj σ a i j hs n :
  free_area σ a (S n) ->
  pair_storage fn self obj σ (slot i a) (slot j (a+8)) hs ->
  capacity (entry_state σ hs) n.
Proof.
  intros Ha [_ Halloc]. exists (a+16). by eapply area_tail.
Qed.

Lemma reserve_capacity fn self obj σ n :
  pair_layout fn -> capacity σ (S n) ->
  ∃ a b hs, pair_storage fn self obj σ a b hs ∧ capacity (entry_state σ hs) n.
Proof.
  intros Hlayout [a Harea].
  destruct (fresh_ids σ.(st_heap).(hs_allocs)) as (i & j & Hi & Hj & Hne).
  destruct (proj1 Harea) as [d Hd].
  have H1 : room σ i a by eapply pointer_room; [exact Harea|done|exists d;done|lia|lia].
  have H2 : room σ j (a+8) by eapply pointer_room; [exact Harea|done|exists (d+1);lia|lia|lia].
  destruct (reserve_at _ self obj _ _ _ _ _ Hlayout H1 H2 Hne (Z.le_refl _)) as [hs H].
  exists (slot i a),(slot j (a+8)),hs. split; first done. by eapply capacity_tail.
Qed.
