From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells TruthOps MemCopyModel
  UnicodeClass UnicodeUnit UnicodeReadHit UnicodeData WideCharStorage UCS4Input UCS4Room UCS4Widen
  FromWideWord FromWideScanFrame FromWideFrame FromWideEntry FromWideClass FromWideAllocate
  FromWideDispatch FromWideRoom.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Long.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition fw_written e r f p h path width s Φ :=
    (fw_record f p h s -∗ char_location h path width -∗
      p ↦ units Wide s -∗ data_pointer h path ↦ native_units width s -∗
      WPs Goto "#7" {{ fw_blocks e r f, fw_post f Φ }})%I.

  (* The multiplication takes place in Py_ssize_t before conversion
     to size_t. Its bound follows from the successful allocation. *)
  Lemma wps_fw_long e links r f p h path s Φ :
    valid_text s -> (character_count s * 4) ∈ i64 -> (character_count s * 4) ∈ u64 ->
    fntbl_entry (fw_memcpy e) memcpy_body -∗ data_entries (fw_data e) links path -∗
    fw_record f p h s -∗ char_location h path LongWidth -∗
    p ↦ units Wide s -∗ native_room (data_pointer h path) LongWidth (length s) -∗
    fw_written e r f p h path LongWidth s Φ -∗
    WPs Goto "#10" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hvalid Hi Hu) "Hcopy Hdata ([Hp Hn] & Hd & Hrest) Hloc Hsrc Hdst Hnext".
    iDestruct "Hdst" as "(_ & %old & %Hlen & Hdst)".
    fw_jump r. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_fw_pointer with "Hdata Hd Hloc"). iIntros "Hd Hloc".
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply wp_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 4 i64) 4); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (character_count s) 4 (character_count s * 4));
      [done|done|done|done|].
    iIntros (u Hprod). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hprod) Hu). iIntros (size Hsize).
    have Hbytes : length old = length (units UCS4 s) by rewrite units_length.
    rewrite Z.mul_comm -ucs_byte_count in Hsize.
    rewrite (wchar_bytes _ Hvalid).
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hbytes Hsize with "Hcopy Hdst Hsrc") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (x) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iEval (rewrite -(wchar_bytes _ Hvalid)) in "Hsrc".
    by iApply ("Hnext" with "[$Hp $Hn $Hd $Hrest] Hloc Hsrc Hdst").
  Qed.
End Long.
