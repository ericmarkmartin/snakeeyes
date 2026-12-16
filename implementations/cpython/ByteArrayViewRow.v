From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import Fields InitVar UnicodeInput BytesLoan BytesViewRow
  ByteArrayView ByteArrayViewApi.
From SnakeEyes.Examples.StringBuffers Require Import Code Proof.

Local Open Scope Z_scope.

Section Physical.
  Context `{!refinedcG Σ}.

  Definition bytearray_fields p q empty k bs :=
    (size_word p (Z.of_nat (length (bs : list byte))) ∗
      array_route p q (Z.of_nat (length bs)) k empty)%I.

  Lemma read_bytearray_fields api get empty size p q k bs :
    bytearray_entries api get empty size -∗
    reads_ptr (bytearray_fields p q empty k bs) (call_ptr api p) k.
  Proof.
    iIntros "(Hfn & Hget & Hsize)".
    iApply (read_PyByteArray_AsString with "Hfn Hget").
    by iApply (wp_Py_SIZE_word with "Hsize").
  Qed.

  (* The zero-length case reads the global zero byte. A nonempty
     row exposes the logical start, which can be an interior pointer. *)
  Theorem wp_first_physical client api get empty size p q k frac bs :
    (frac ≤ 1)%Qp ->
    fntbl_entry client (impl_client_first api) -∗ bytearray_entries api get empty size -∗
    bytearray_fields p q empty k bs -∗ k ↦{frac} terminated bs -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v u8 = Some (hd 0 (byte_val <$> bs))⌝ ∗
      bytearray_fields p q empty k bs ∗ k ↦{frac} terminated bs }}.
  Proof.
    iIntros (Hfrac) "Hfn Hentries Hfields Hdata".
    iApply (wp_first_loan with "Hfn").
    iPoseProof (read_bytearray_fields _ _ _ _ p q k bs with "Hentries") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields".
    iExists k, (k ↦{frac} terminated bs)%I. iSplitL "Hdata".
    - iApply (lend_bytes _ _ _ _ Hfrac with "Hdata"). by iIntros "$".
    - iIntros "Hdata". by iFrame.
  Qed.

  Definition array_contents k data :=
    (∃ bs, ⌜byte_val <$> bs = data⌝ ∗ k ↦ terminated bs)%I.

  Theorem wp_zero_first_physical client api get empty size p q k b bs :
    fntbl_entry client (impl_client_zero_first api) -∗ bytearray_entries api get empty size -∗
    bytearray_fields p q empty k (b :: bs) -∗ k ↦ terminated (b :: bs) -∗
    WP call_ptr client p {{ _, bytearray_fields p q empty k (byte0 :: bs) ∗
      k ↦ terminated (byte0 :: bs) }}.
  Proof.
    iIntros "Hfn Hentries Hfields Hdata".
    iApply (wp_zero_first_loan _ _ _ (byte_val b) (byte_val <$> bs) with "Hfn").
    iPoseProof (read_bytearray_fields _ _ _ _ p q k (b :: bs) with "Hentries") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields".
    iExists k, (array_contents k). iSplitL "Hdata".
    - iDestruct (bytes_address with "Hdata") as %Hnz.
      iExists (b :: bs). iFrame "Hdata". iSplit; first by rewrite val_to_of_loc.
      iIntros (changed Hlen) "Hchanged". iModIntro. iExists changed. by iFrame.
    - iIntros "(%changed & %Hbytes & Hchanged)".
      have -> : changed = byte0 :: bs by apply same_octets.
      by iFrame.
  Qed.
End Physical.
