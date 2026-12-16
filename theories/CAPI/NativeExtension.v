From caesium Require Import notation.

(* Add the caller's memory to a finite execution. At the end the
   allocation table still records even the blocks freed during the
   path. A single separation check there suffices for the entire
   execution, including newly chosen stack locations. *)
Definition separate_from (extra h : heap_state) :=
  ∀ i al, h.(hs_allocs) !! i = Some al ->
    extra.(hs_allocs) !! i = None ∧
    heap_range_free extra.(hs_heap) al.(al_start) al.(al_len).

Definition with_heap (h extra : heap_state) : heap_state :=
  {| hs_heap := h.(hs_heap) ∪ extra.(hs_heap);
     hs_allocs := h.(hs_allocs) ∪ extra.(hs_allocs) |}.

Definition with_caller (σ : state) extra :=
  {| st_heap := with_heap σ.(st_heap) extra; st_fntbl := σ.(st_fntbl) |}.

Definition no_caller : heap_state := {| hs_heap := ∅; hs_allocs := ∅ |}.

Lemma empty_separate h : separate_from no_caller h.
Proof. intros i al _. split; first apply lookup_empty. intros p _. apply lookup_empty. Qed.

Lemma without_caller σ : with_caller σ no_caller = σ.
Proof.
  destruct σ as [[h a] f]. unfold with_caller, with_heap, no_caller.
  cbn [st_heap hs_heap hs_allocs st_fntbl]. by rewrite !map_union_empty.
Qed.

Lemma lookup_extended a v A L h other :
  heap_lookup a v A L h -> heap_lookup a v A L (h ∪ other).
Proof.
  revert a. induction v as [|b v IH]; first done.
  intros a [(i & k & H & HA & HL) Hrest]. split; last by apply IH.
  exists i,k. split; last done. rewrite lookup_union_l'; [done|by eexists].
Qed.

Lemma at_extended l ly v P h other :
  heap_at l ly v P h -> heap_at l ly v P (h ∪ other).
Proof.
  intros (Hi & Hl & Hv & H). split; first done. split; first done.
  split; first done. by apply lookup_extended.
Qed.

Lemma bounds_extended l size h other :
  heap_state_loc_in_bounds l size h ->
  heap_state_loc_in_bounds l size (with_heap h other).
Proof.
  intros (i & al & Hi & H & Hrest). exists i,al. split; first done. split; last done.
  cbn [with_heap hs_allocs]. rewrite lookup_union_l'; [done|by eexists].
Qed.

Lemma allocate_extended a v i h other :
  heap_alloc a v i (h ∪ other) = heap_alloc a v i h ∪ other.
Proof.
  apply map_eq. intros p. unfold heap_alloc.
  destruct (decide (a ≤ p < a + length v)) as [Hp|Hp].
  - rewrite lookup_union_l'; last by rewrite heap_update_lookup_in_range //; eexists.
    by rewrite !(heap_update_lookup_in_range _ _ _ _ _ _ Hp).
  - have Hout : p < a ∨ a + length v ≤ p by lia.
    by rewrite lookup_union !(heap_update_lookup_not_in_range _ _ _ _ _ _ Hout) !lookup_union.
Qed.

Lemma free_extended a n h other :
  heap_range_free other a n ->
  heap_free a n (h ∪ other) = heap_free a n h ∪ other.
Proof.
  intros Hfree. apply map_eq. intros p.
  destruct (decide (a ≤ p < a + n)) as [Hp|Hp].
  - by rewrite (lookup_union_l _ _ _ (Hfree p Hp)) !(heap_free_lookup_in_range _ _ _ _ Hp).
  - by rewrite lookup_union !(heap_free_lookup_not_in_range _ _ _ _ Hp) !lookup_union.
Qed.

Lemma update_extended l old v flk σ extra ly P :
  heap_at l ly old P σ.(st_heap).(hs_heap) ->
  has_layout_val v ly ->
  heap_fmap (heap_upd l v flk) (with_caller σ extra) =
    with_caller (heap_fmap (heap_upd l v flk) σ) extra.
Proof.
  intros (_ & _ & Hlen & H) Hv. unfold has_layout_val in Hv,Hlen.
  unfold heap_fmap, with_caller, with_heap. cbn [st_heap hs_heap hs_allocs st_fntbl].
  f_equal. f_equal. apply map_eq. intros p. unfold heap_upd.
  destruct (decide (l.2 ≤ p < l.2 + length v)) as [Hp|Hp].
  - rewrite lookup_union_l'; last by rewrite heap_update_lookup_in_range //; eexists.
    rewrite !(heap_update_lookup_in_range _ _ _ _ _ _ Hp) lookup_union_l'; first done.
    apply (heap_lookup_is_Some _ _ _ _ _ _ H). lia.
  - have Hout : p < l.2 ∨ l.2 + length v ≤ p by lia.
    by rewrite lookup_union !(heap_update_lookup_not_in_range _ _ _ _ _ _ Hout) !lookup_union.
Qed.
