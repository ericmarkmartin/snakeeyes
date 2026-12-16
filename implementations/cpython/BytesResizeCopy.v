From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask IntegerCell ReserveCells TruthOps UCS4Widen
  MemCopyModel BufferStorage UTF8FillFrame BytesWriterCleanup BytesWriterArea
  BytesResizeCode BytesResizeFrame BytesResizeString.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition growth_copy e f :=
  Call (Val (fe_copy e)) [use{PtrOp} (Val (gf_dest f));
    ((!{PtrOp} (Val (gf_writer f))) at{struct_bytes_writer} "small_buffer");
    UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val (gf_pos f)))]%E.

Section Copy.
  Context `{!refinedcG Σ}.

  (* The memcpy arguments use the saved position, leaving every
     uninitialized byte of the small buffer outside the read. *)
  Lemma wps_growth_copy e f wr p n data s Q Φ :
    (length data ≤ n)%nat ->
    fntbl_entry (fe_copy e) memcpy_body -∗ loc_in_bounds wr 552 -∗
    pointer_word (gf_dest f) p -∗ pointer_word (gf_writer f) wr -∗
    integer_field (gf_pos f) i64 (Z.of_nat (length data)) -∗
    writer_output wr data -∗ byte_block p n -∗
    (gf_dest f ↦|void*| -∗ pointer_word (gf_writer f) wr -∗
      integer_field (gf_pos f) i64 (Z.of_nat (length data)) -∗
      writer_output wr data -∗ writer_filled p n data -∗ WPs s {{ Q, Φ }}) -∗
    WPs (expr: (growth_copy e f); s) {{ Q, Φ }}.
  Proof.
    iIntros (Hlen) "Hcopy #Hb Hd Ha Hp [Hsrc Hback] Hdst Hnext".
    iEval (rewrite (split_block _ _ _ Hlen)) in "Hdst".
    iDestruct "Hdst" as "[(%old & %Hold & Hdst) Htail]".
    wps_bind. rewrite /growth_copy. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hd"). iIntros "Hd".
    iApply (resize_member _ _ "small_buffer" ltac:(by eexists) with "Hb Ha"). iIntros "Ha".
    iApply wp_operand. iApply (wp_read_integer with "Hp"). iIntros (v Hv) "Hp".
    have Hrange : Z.of_nat (length data) ∈ u64.
    { have Hsize := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ Z.of_nat (length data) ≤ 2^63-1) in Hsize.
      change (0 ≤ Z.of_nat (length data) ≤ 2^64-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hrange). iIntros (u Hu).
    have Hdata : length old = length (scan_bytes data) by rewrite /scan_bytes length_fmap.
    have Hcount : val_to_Z u u64 = Some (Z.of_nat (length (scan_bytes data)))
      by rewrite /scan_bytes length_fmap.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hdata Hcount with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (forget_word with "Hd") as "Hd".
    by iApply ("Hnext" with "Hd Ha Hp [$Hsrc $Hback] [$Hdst $Htail]").
  Qed.
End Copy.
