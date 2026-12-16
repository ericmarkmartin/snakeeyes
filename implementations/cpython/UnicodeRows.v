From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIStorage CompactASCII CompactOrdinal
  CharData UnicodeData UnicodeHeader UnicodeInline UnicodeUnit
  UnicodeReadBounds UnicodeReadHit UnicodeReadAccess.

Local Open Scope Z_scope.

Definition wide_width n := if decide (n < 65536) then ShortWidth else LongWidth.

Lemma wide_kind n : unit_kind (wide_width n) = character_width n.
Proof. rewrite /wide_width /character_width. by case_decide. Qed.

Lemma wide_type n : unit_type (wide_width n) = character_type n.
Proof. rewrite /wide_width /character_type. by case_decide. Qed.

Section Rows.
  Context `{!refinedcG Σ}.

  Lemma compact_location p width ascii :
    compact_header p (unit_kind width) ascii -∗ loc_in_bounds (inline_data p ascii) 0 -∗
    char_location p (CompactData ascii) width.
  Proof.
    iIntros "(%n & %H & Hstate) #Hbound". destruct H as [Hkind [Hcompact Hascii]].
    iExists n. iFrame "Hstate". rewrite /data_fields. by iFrame "Hbound".
  Qed.

  Lemma byte_units_at q i bs :
    (q +ₗ i) ↦ scan_bytes bs -∗
    [∗ list] j ↦ b ∈ bs, code_unit q ByteWidth (i + Z.of_nat j) (byte_val b).
  Proof.
    revert i. induction bs as [|b bs IH]; first by iIntros.
    intros i. rewrite /scan_bytes fmap_cons heap_mapsto_cons big_sepL_cons.
    iIntros "[Hb Htail]". iSplitL "Hb".
    - rewrite /code_unit unit_offset. change (unit_kind ByteWidth) with 1.
      rewrite Z.mul_1_l Z.add_0_r.
      iSplit; first by iPureIntro; apply has_layout_loc_1.
      iExists 1%Qp, [MByte b None]. by iFrame.
    - rewrite shift_loc_assoc.
      iPoseProof (IH (i+1) with "Htail") as "Htail".
      iApply (big_sepL_mono with "Htail"). iIntros (j x _) "Hunit".
      by replace (i + Z.of_nat (S j)) with (i + 1 + Z.of_nat j) by lia.
  Qed.

  Lemma ascii_units q data :
    ascii_content q data -∗ unit_array q ByteWidth data.
  Proof.
    iIntros "(%bs & %Heq & Hbytes)". subst data. rewrite /unit_array big_sepL_fmap.
    iPoseProof (byte_units_at q 0 bs) as "Hunits". rewrite shift_loc_0.
    by iApply "Hunits".
  Qed.

  (* Publish the initialized cells as an immutable read row. The
     allocation premise only supplies the physical header and storage. *)
  Definition fresh_ascii data p :=
    (∃ old, ⌜word_aligned p ∧ length old = length data⌝ ∗
      char_shape p data ∗ compact_header p 1 true ∗ inline_data p true ↦ old)%I.

  Definition ascii_row data p := char_row p (CompactData true) ByteWidth data.

  Lemma fresh_ascii_storage data p :
    fresh_ascii data p -∗ ascii_storage data (ascii_row data) p.
  Proof.
    iIntros "(%old & %H & Hshape & Hheader & Hold)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Hbound".
    iExists old. iFrame "Hheader Hold". iSplit; first done.
    iIntros "Hheader Hbytes". rewrite /ascii_row /char_row. iFrame "Hshape".
    iSplitL "Hheader".
    - by iApply (compact_location _ ByteWidth with "Hheader Hbound").
    - by iApply (ascii_units with "Hbytes").
  Qed.

  Definition fresh_wide n p :=
    (char_shape p [n] ∗ compact_header p (character_width n) false ∗
      inline_data p false ↦|it_layout (character_type n)|)%I.

  Definition wide_row n p := char_row p (CompactData false) (wide_width n) [n].

  Lemma fresh_wide_storage n p :
    fresh_wide n p -∗ character_storage p n (wide_row n p).
  Proof.
    iIntros "(Hshape & Hheader & Hcell)".
    iDestruct (heap_mapsto_layout_has_layout with "Hcell") as %Hl.
    iFrame "Hheader Hcell". iIntros (v Hv) "Hheader Hcell".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hcell") as "#Hbound".
    rewrite /wide_row /char_row. iFrame "Hshape". iSplitL "Hheader".
    - iApply (compact_location with "[Hheader] Hbound"). by rewrite wide_kind.
    - rewrite /unit_array big_sepL_singleton /code_unit /unit_address offset_loc_0 wide_type.
      iSplit; first done. iExists 1%Qp, v. by iFrame.
  Qed.
End Rows.
