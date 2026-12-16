From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen ASCIIMask BufferStorage
  MemCopyModel UTF8FillCode ByteArrayConcatFrame ByteArrayConcatSpan ConcatCopy BytesAddress
  BytesConcatFrame BytesAppendFrame BytesAppendLength.

Local Open Scope string_scope.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (n : nat).

  (* Resize can replace the destination. Both the pointer and the
     exported span are read from memory again before memcpy. *)
  Definition ip_fill e view pv n Φ :=
    (fntbl_entry (bc_start e) impl_PyBytes_AS_STRING ∗
      fntbl_entry (ac_copy (bc_buffers e)) memcpy_body ∗
      ∃ q origin ys, pointer_word pv q ∗ loc_in_bounds q 40 ∗
        byte_block (q +ₗ 32 +ₗ Z.of_nat n) (length ys) ∗ ac_span view origin ys ∗
        (pointer_word pv q -∗ (q +ₗ 32 +ₗ Z.of_nat n) ↦ scan_bytes ys -∗
          ac_span view origin ys -∗ ip_release e view (Φ VOID)))%I.

  Lemma wps_ip_copy e s pv n Φ :
    ip_saved s pv n -∗ ip_fill e (bc_view s) pv n Φ -∗
    WPs Goto "#13" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "[(Ha & Hb & Ht) Hn] (Hstart & Hcopy & %q & %origin & %ys & Hp & #Hq & Hdest & Hsrc & Hnext)".
    iAssert (loc_in_bounds (q +ₗ 32 +ₗ Z.of_nat n) 0) as "#Hdst".
    { iDestruct "Hdest" as (old) "[_ Hraw]". by iApply heap_mapsto_loc_in_bounds_0. }
    iPoseProof (read_cursor (bc_left s) pv) as "#Hlocal".
    iPoseProof (read_word _ _ _ q with "Hlocal") as "#Harg".
    iPoseProof (read_bytes_address with "Hstart Hq Harg") as "#Hbase".
    iPoseProof (read_ip_size s n) as "#Hlen".
    iPoseProof (read_concat_offset with "Hbase Hlen Hdst") as "#Haddress".
    bc_jump. bc_jump.
    iApply (wps_concat_copy with "Hcopy Haddress [Ha Hp Hn] Hdest Hsrc"); first by iFrame.
    iIntros "[[Ha Hp] Hn] Hdest Hsrc".
    by iApply (wps_ip_done e s pv n with "[$Ha $Hb $Ht $Hn] (Hnext Hp Hdest Hsrc)").
  Qed.
End Copy.
