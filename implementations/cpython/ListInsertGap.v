From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Stack Ssize PointerArray.
From SnakeEyes.CPython Require Import ListSlots ListInsertSlots ListInsertFrame ListClip ListShift.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma length_insert_at {A} (xs : list A) j q : length (insert_at xs j q) = S (length xs).
Proof.
  rewrite /insert_at length_app length_cons length_take length_drop. lia.
Qed.

Lemma fmap_insert_at {A B} (f : A -> B) xs j q :
  f <$> insert_at xs j q = insert_at (f <$> xs) j (f q).
Proof.
  rewrite /insert_at /insertion_offset length_fmap fmap_app fmap_take fmap_cons fmap_drop. done.
Qed.

Section Gap.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_insert_gap env e f base xs n cap j q Φ :
    has_layout_loc (ins_items f) void* -> n = Z.of_nat (length xs) ->
    n ≤ max_int i64 -> n < cap ->
    ins_items f ↦ val_of_loc base -∗ number (ins_where f) (clip_insert n j) -∗
    number (ins_i f) (n-1) -∗ list_slots token base xs cap -∗
    (ins_items f ↦ val_of_loc base -∗ number (ins_where f) (clip_insert n j) -∗
      ins_i f ↦|it_layout i64| -∗ (base offset{void*}ₗ clip_insert n j) ↦|void*| -∗
      ((base offset{void*}ₗ clip_insert n j) ↦ val_of_loc q -∗
        list_slots token base (insert_at xs j q) cap) -∗
      WPs Goto "#7" {{ ins_blocks env e f, Φ }}) -∗
    WPs Goto "#5" {{ ins_blocks env e f, Φ }}.
  Proof.
    iIntros (Ht -> Hmax Hroom) "Ht Hj Hi Hslots Hnext".
    iDestruct (list_slots_extend _ _ _ _ Hroom with "Hslots") as "(Harray & Hgap & Hclose)".
    have Hbounds := clip_insert_bound (length xs) j ltac:(lia).
    rewrite clip_insert_offset in Hbounds. rewrite clip_insert_offset.
    set k := insertion_offset xs j.
    have Hpref : length (take k xs) = k by rewrite length_take; lia.
    have Hsum : k + length (drop k xs) = Z.of_nat (length xs) by rewrite length_drop; lia.
    iAssert (pointer_array base 1 (take k xs ++ drop k xs)) with "[Harray]" as "Harray";
      first by rewrite take_drop.
    iEval (rewrite pointer_array_app Hpref) in "Harray".
    iDestruct "Harray" as "[Hprefix Hsuffix]".
    iEval (rewrite -Hsum) in "Hgap Hi".
    iApply (wps_ins_shift _ _ _ _ k (drop k xs) _ Ht (proj1 Hbounds) ltac:(lia)
      with "Ht Hj Hi Hsuffix Hgap").
    iIntros "Ht Hj Hi Hgap Hsuffix".
    iDestruct (heap_mapsto_layout_has_layout with "Hgap") as %Hslot.
    iApply ("Hnext" with "Ht Hj Hi Hgap [Hprefix Hsuffix Hclose]").
    iIntros "Hq". iApply ("Hclose" with "[] [Hprefix Hq Hsuffix]").
    { by rewrite length_insert_at. }
    rewrite /insert_at pointer_array_app Hpref pointer_array_cons offset_loc_offset_loc. by iFrame.
  Qed.
End Gap.
