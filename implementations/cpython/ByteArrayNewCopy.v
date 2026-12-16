From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  ASCIIMask BufferStorage MemCopyModel BytesNewAmount BytesNewCopy
  ByteArrayNewFrame ByteArrayNewFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Definition array_copy_entry e data :=
    (if data is Some _ then fntbl_entry (an_copy e) memcpy_body else emp)%I.

  Definition array_payload base n data :=
    match data with
    | None => byte_block base n
    | Some bytes => base ↦ scan_bytes bytes
    end%I.

  Lemma wps_array_copy e a b c d p base src q n bytes Φ :
    length bytes = n -> fntbl_entry (an_copy e) memcpy_body -∗
    loc_in_bounds p 56 -∗ pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    pointer_word d p -∗ pointer_word (p +ₗ 32) base -∗
    src ↦{q} scan_bytes bytes -∗ byte_block base n -∗
    (pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
      pointer_word d p -∗ pointer_word (p +ₗ 32) base -∗
      src ↦{q} scan_bytes bytes -∗ base ↦ scan_bytes bytes -∗
      WPs Goto "#8" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}) -∗
    WPs Goto "#9" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros (Hlen) "Hcopy #Hp Ha Hb Hd Hdata Hsrc (%raw & %Hraw & Hdst) Hnext".
    iPoseProof (read_array_base d p base with "Hp") as "#Hbase".
    array_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hbase" with "[$Hd $Hdata]"). iIntros "[Hd Hdata]".
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_bytes_unsigned with "Hb"). iIntros (u Hu) "Hb".
    have Hbytes : length raw = length (scan_bytes bytes) by rewrite /scan_bytes length_fmap Hlen.
    have Hcount : val_to_Z u u64 = Some (Z.of_nat (length (scan_bytes bytes)))
      by rewrite /scan_bytes length_fmap Hlen.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hbytes Hcount with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Ha Hb Hd Hdata Hsrc Hdst").
  Qed.
End Copy.
