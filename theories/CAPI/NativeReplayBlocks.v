From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeExtension.

(* Work backwards on allocation records and forwards on the actual
   steps. Allocating adds an identity. Freeing changes only its live
   bit, so the same separation facts remain available before a free. *)
Lemma allocate_in_caller h k l v t extra :
  alloc_new_block h k l v t -> separate_from extra t ->
  separate_from extra h ∧
  alloc_new_block (with_heap h extra) k l v (with_heap t extra).
Proof.
  intros H. destruct H as [h l i k v al Hi Hfresh Hrange Hfree].
  intros Hsep. pose proof (Hsep i al ltac:(cbn [hs_allocs]; by simplify_map_eq)) as [Hid Hbytes].
  split.
  - intros j y Hy. apply Hsep. cbn [hs_allocs]. rewrite lookup_insert_ne; first done.
    by intros ->; simplify_eq.
  - unfold with_heap. cbn [hs_heap hs_allocs]. rewrite -insert_union_l -allocate_extended.
    refine (AllocNewBlock _ l i k v Hi _ Hrange _).
    + cbn [hs_allocs]. by rewrite lookup_union_l.
    + intros p Hp. cbn [hs_heap]. by rewrite (lookup_union_l _ _ _ (Hbytes p Hp)) Hfree.
Qed.

Lemma blocks_in_caller h k ls vs t extra :
  alloc_new_blocks h k ls vs t -> separate_from extra t ->
  separate_from extra h ∧
  alloc_new_blocks (with_heap h extra) k ls vs (with_heap t extra).
Proof.
  induction 1 as [h k|h m t l v ls k vs H Hs IH]; intros Hsep.
  - by split; last constructor.
  - destruct (IH Hsep) as [Hmid Hrest].
    destruct (allocate_in_caller _ _ _ _ _ _ H Hmid) as [Hbefore Hfirst].
    split; first done. by econstructor.
Qed.

Lemma free_in_caller h k l ly t extra :
  free_block h k l ly t -> separate_from extra t ->
  separate_from extra h ∧
  free_block (with_heap h extra) k l ly (with_heap t extra).
Proof.
  intros H. destruct H as [h l i ly k v live dead Hi Hal Hv Hbytes].
  intros Hsep. pose proof (Hsep i dead ltac:(cbn [hs_allocs]; by simplify_map_eq)) as [Hid Hrange].
  split.
  - intros j y Hy. destruct (decide (i = j)) as [->|Hne].
    + have -> : y = live by congruence. by split.
    + apply Hsep. cbn [hs_allocs]. by rewrite lookup_insert_ne.
  - unfold with_heap. cbn [hs_heap hs_allocs]. rewrite -insert_union_l.
    rewrite -(free_extended _ _ _ _ Hrange).
    refine (FreeBlock _ l i ly k v Hi _ Hv _).
    + cbn [hs_allocs]. by rewrite lookup_union_l.
    + by apply lookup_extended.
Qed.

Lemma release_in_caller h k slots t extra :
  free_blocks h k slots t -> separate_from extra t ->
  separate_from extra h ∧
  free_blocks (with_heap h extra) k slots (with_heap t extra).
Proof.
  induction 1 as [h k|h m t l ly ls k H Hs IH]; intros Hsep.
  - by split; last constructor.
  - destruct (IH Hsep) as [Hmid Hrest].
    destruct (free_in_caller _ _ _ _ _ _ H Hmid) as [Hbefore Hfirst].
    split; first done. by econstructor.
Qed.
