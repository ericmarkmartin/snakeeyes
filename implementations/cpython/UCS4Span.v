From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Input UCS4Widen UCS4Frame
  TruthOps TruthDispatch.

Local Open Scope Z_scope.

Definition unit_distance (start finish : loc) width :=
  (UnOp (CastOp (IntOp i64)) (IntOp ptrdiff_t)
    ((use{PtrOp} (Val finish)) sub_ptr{it_layout (unit_type width), PtrOp, PtrOp}
       (use{PtrOp} (Val start))))%E.

Definition ucs_distance a := unit_distance (cv_iter a) (cv_end a).

Lemma unit_positive width : 0 < unit_kind width.
Proof. by destruct width. Qed.

Lemma unit_scale width :
  Z.of_nat (ly_size (it_layout (unit_type width))) = unit_kind width.
Proof. by destruct width. Qed.

Section Span.
  Context `{!refinedcG Σ}.

  Lemma ucs_input_bounds d width s i :
    (i <= length s)%nat ->
    ucs_input d width s -∗ loc_in_bounds (source_at d width i) 0.
  Proof.
    iIntros (Hi) "(_ & %q & %zero & _ & Hraw & _)".
    iDestruct (heap_mapsto_loc_in_bounds with "Hraw") as "#Hsrc".
    iApply (loc_in_bounds_offset with "Hsrc"); first done.
    all: rewrite /source_at unit_offset; simpl; unfold addr.
    - have := unit_positive width. nia.
    - rewrite native_length /character_count.
      have := unit_positive width. nia.
  Qed.

  Lemma ucs_input_alive d width s :
    ucs_input d width s -∗ alloc_alive_loc (source_at d width (length s)).
  Proof.
    iIntros "(_ & %q & %zero & %Hzero & _ & Hzero)".
    iDestruct (source_end_live _ _ _ _ Hzero with "Hzero") as "[_ $]".
  Qed.

  (* C computes end - iter in source elements, including for a
     two-byte representation. Both addresses belong to the same live
     allocation. The original signed length justifies ptrdiff_t. *)
  Lemma wp_unit_distance_at (start finish : loc) width d (count : nat) (P : iProp Σ) (Φ : val -> iProp Σ) :
    Z.of_nat count ∈ i64 ->
    (P ⊢ alloc_alive_loc (source_at d width count)) ->
    loc_in_bounds d 0 -∗ loc_in_bounds (source_at d width count) 0 -∗
    pointer_word start d -∗ pointer_word finish (source_at d width count) -∗
    P -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat count)⌝ -∗
      pointer_word start d -∗ pointer_word finish (source_at d width count) -∗
      P -∗ Φ v) -∗
    WP unit_distance start finish width {{ Φ }}.
  Proof.
    iIntros (Hn Hlive) "#Hstart #Hend Hi He Hinput Hnext".
    rewrite /unit_distance. iApply wp_operand.
    iApply wp_left_operand. iApply (read_cursor with "He"). iIntros "He".
    iApply wp_right_operand. iApply (read_cursor with "Hi"). iIntros "Hi".
    destruct (val_of_Z_is_Some None ptrdiff_t _ Hn) as [v Hv].
    iApply (wp_ptr_diff _ _ _ _ _ _ v with "Hend Hstart");
      [apply val_to_of_loc|apply val_to_of_loc| |done|by destruct width|].
    - rewrite /source_at unit_offset unit_scale.
      change (val_of_Z ((d.2 + unit_kind width * Z.of_nat count - d.2) / unit_kind width)
        ptrdiff_t None = Some v).
      replace (d.2 + unit_kind width * Z.of_nat count - d.2)
        with (Z.of_nat count * unit_kind width) by ring.
      rewrite Z.div_mul; first done. have := unit_positive width. lia.
    - iSplit; first by iApply (Hlive with "Hinput").
      iNext. iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hv) Hn). iIntros (u Hu).
      by iApply ("Hnext" with "[] Hi He Hinput").
  Qed.

  Lemma wp_unit_distance a width d s (P : iProp Σ) (Φ : val -> iProp Σ) :
    character_count s ∈ i64 ->
    (P ⊢ alloc_alive_loc (source_at d width (length s))) ->
    loc_in_bounds d 0 -∗ loc_in_bounds (source_at d width (length s)) 0 -∗
    pointer_word (cv_iter a) d -∗ pointer_word (cv_end a) (source_at d width (length s)) -∗
    P -∗
    (∀ v, ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
      pointer_word (cv_iter a) d -∗ pointer_word (cv_end a) (source_at d width (length s)) -∗
      P -∗ Φ v) -∗
    WP ucs_distance a width {{ Φ }}.
  Proof. apply wp_unit_distance_at. Qed.

  Lemma wp_ucs_distance a width d s (Φ : val -> iProp Σ) :
    character_count s ∈ i64 ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_end a) (source_at d width (length s)) -∗
    ucs_input d width s -∗
    (∀ v, ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
      pointer_word (cv_iter a) d -∗ pointer_word (cv_end a) (source_at d width (length s)) -∗
      ucs_input d width s -∗ Φ v) -∗
    WP ucs_distance a width {{ Φ }}.
  Proof.
    iIntros (Hn) "Hi He Hinput Hnext".
    iDestruct (ucs_input_bounds d width s 0 ltac:(lia) with "Hinput") as "#Hstart".
    iDestruct (ucs_input_bounds d width s (length s) ltac:(lia) with "Hinput") as "#Hend".
    rewrite source_at_zero.
    iApply (wp_unit_distance _ _ _ _ _ _ Hn with "Hstart Hend Hi He Hinput Hnext").
    by iIntros "H"; iApply ucs_input_alive.
  Qed.
End Span.
