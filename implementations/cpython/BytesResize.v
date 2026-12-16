From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ShortCircuit GCLinkFields ReserveCells IntegerCell
  UTF8FillFrame UTF8FillBuffer BytesWriterRow BytesWriterFrame BytesWriterDrop BytesWriterCleanup
  BytesWriter BytesResizeCode BytesResizeFrame BytesResizeRow BytesResizeString BytesResizePosition.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Growth.
  Context `{!refinedcG Σ}.

  (* First growth of a non-overallocating bytes writer, including
     arbitrary initialized prefixes of the 512-byte small array.
     The minimum size remains with _Prepare throughout. *)
  Theorem wp__PyBytesWriter_Resize e w g wr v n data Err R :
    val_to_Z v i64 = Some (Z.of_nat n) -> (length data ≤ 512 < n)%nat ->
    growth_entries e w g -∗ writer_fixed wr -∗ integer_field (wr +ₗ 32) i32 1 -∗
    integer_field (wr +ₗ 8) i64 512 -∗ writer_output wr data -∗ growth_request g n Err R -∗
    WP prepare_call (we_resize w) wr (writer_end wr WriterSmall data) v
      {{ growth_result wr n data Err R }}.
  Proof.
    iIntros (Hv Hlen) "#Hentries Hfixed Hsmall Hcap Hdata Hreq".
    iPoseProof "Hentries" as "[#Hfn _]".
    iDestruct (growth_open with "Hfixed Hsmall Hcap") as
      "(Hp & (#Hbound & Hsmall & _) & Hcap & Harray & Hover)".
    iApply (wp_growth_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f) "Ha Hb Hc (Hd & Hk & Hl)".
    iPoseProof (resize_member (gf_writer f) wr "overallocate" ltac:(by eexists)
      with "Hbound") as "#Hflag".
    writer_jump. wps_bind. iApply (wp_read_integer with "Hc"). iIntros (u Hu) "Hc".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hu with "Hl"). iIntros "Hl".
    wps_bind. iApply wp_and_left.
    iApply (wp_signed_cell with "Hflag Ha Hover"). iIntros (z Hz) "Ha Hover".
    rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. writer_jump.
    iPoseProof (forget_integer with "Hc") as "Hc".
    iApply (wps_growth_position _ _ _ _ _ _ _ _ _ Hlen with
      "Hentries Ha Hb Hc Hd Hk Hl [Hsmall Hcap Harray Hover] Hp Hdata Hreq").
    rewrite /growth_header /writer_fields /growth_flags. by iFrame "∗ Hbound".
  Qed.
End Growth.
