From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIMask BufferStorage UnicodeUnit UnicodeAllocation
  UTF8FillFrame UTF8FillEncode UTF8FillKnown BytesWriterArea BytesWriter
  BytesResizeStorage BytesResizeService Latin1Bytes Latin1Frame Latin1Size
  Latin1Buffer Latin1Encoder.

Local Open Scope Z_scope.

Lemma latin_output_room data :
  Z.of_nat (length data) ≤ latin_limit -> Z.of_nat (length (latin_utf8 data)) < max_int i64.
Proof.
  rewrite latin_limit_value. intros Hn. have Hlen := latin_length data.
  change (Z.of_nat (length (latin_utf8 data)) < 9223372036854775807). lia.
Qed.

Section Encoder.
  Context `{!refinedcG Σ}.
  Implicit Types (Err R : iProp Σ).

  Lemma latin_sized_request e w wr data Err R :
    writer_entries e w -∗ writer_services e w (latin_reservation data) Err R -∗
    latin_request w wr data (prepared_bytes e (latin_utf8 data) Err R wr).
  Proof.
    iIntros "Hentries Hservices". iIntros (v Hv) "Hinit".
    iPoseProof (wp_writer_storage _ _ _ _ _ _ _ Hv with "Hentries Hinit Hservices") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[[%Hnull Hdrop]|Hready]".
    - iLeft. iSplit; first done. iLeft. iFrame "Hdrop". by rewrite val_to_of_loc.
    - iDestruct "Hready" as (p Hp) "(Htest & Hroom & Hnext)".
      iRight. iExists p. iFrame "Hroom Htest". iSplit; first done.
      iIntros "Hfilled". by iApply "Hnext".
  Qed.

  (* The signed size check precedes initialization. In the range
     where the reservation is representable, every return has a
     cleanup proof, including failed first growth. *)
  Theorem wp_ucs1lib_utf8_sized e w wr h d nv q data Err R :
    val_to_Z nv i64 = Some (Z.of_nat (length data)) ->
    Z.of_nat (length data) ≤ latin_limit ->
    fntbl_entry (fe_encode1 e) (latin_body e w) -∗ writer_entries e w -∗
    d ↦{q} scan_bytes data -∗ writer_slot wr -∗
    writer_services e w (latin_reservation data) Err R -∗
    WP encode_to e ByteWidth wr h d nv {{ v,
      d ↦{q} scan_bytes data ∗ prepared_bytes e (latin_utf8 data) Err R wr v }}.
  Proof.
    iIntros (Hv Hn) "Hfn #Hentries Hsrc Hslot Hservices".
    iApply (wp_ucs1lib_utf8_encoder _ _ _ _ _ _ _ _ _ Hv Hn with "Hfn Hentries Hsrc Hslot").
    by iApply (latin_sized_request with "Hentries Hservices").
  Qed.
End Encoder.
