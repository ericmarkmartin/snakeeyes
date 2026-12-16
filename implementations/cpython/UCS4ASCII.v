From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIStorage CompactASCII FeatureSizes
  Fields SizeDispatch Increment CountWord BufferStorage IntegerCell UnicodeData UnicodeUnit
  UnicodeClass UnicodeHeader UnicodeInline UnicodeRecord UnicodeExtent UnicodeRows UnicodeAllocatedRows
  UnicodeNewStorage UnicodeNewFrame UCS4Frame UCS4Header UCS4Input UCS4Worker.

Local Open Scope Z_scope.

Lemma octet_encoded b : i2v (byte_val b) u8 = [MByte b None].
Proof.
  have Hb := byte_in_range b.
  have Hfits : byte_val b ∈ u8 by change (0 ≤ byte_val b ≤ 255); lia.
  rewrite /i2v /val_of_Z (bool_decide_true _ Hfits) bool_decide_false; last lia.
  simpl. f_equal. f_equal. apply byte_eq. simpl.
  change (byte_val b mod 256 = byte_val b). by apply Z.mod_small.
Qed.

Lemma scan_encoding bs : scan_bytes bs = native_units ByteWidth (byte_val <$> bs).
Proof.
  induction bs as [|b bs IH]; first done.
  change (MByte b None :: scan_bytes bs = i2v (byte_val b) u8 ++ native_units ByteWidth (byte_val <$> bs)).
  by rewrite octet_encoded IH.
Qed.

Section Publish.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma ascii_input p s :
    ascii_content (inline_data p true) s -∗
    integer_field (new_end p CompactASCII (character_count s)) u8 0 -∗
    ucs_input (inline_data p true) ByteWidth s.
  Proof.
    iIntros "(%bs & %Heq & Hbytes) (_ & %zero & %Hzero & Hzero)". subst s.
    iSplit.
    - iPureIntro. split; first by apply has_layout_loc_1.
      apply Forall_fmap. apply Forall_forall. intros b _.
      have Hb := byte_in_range b. change (0 ≤ byte_val b ≤ 255). lia.
    - iExists 1%Qp, zero. rewrite scan_encoding. by iFrame.
  Qed.

  (* The caller retains the constructor's allocation ticket, reference
     counts, hash, type evidence and padding. Its trailing zero becomes
     the sentinel witnessing a live payload for cursor comparisons. *)
  Definition ascii_receipt new p s :=
    (⌜has_layout_loc p void*⌝ ∗ object_type p (nu_type new) ∗
     low_count p 1 ∗ upper_half p ∗ integer_field (p +ₗ 24) i64 (-1) ∗
     token ObjectDomain p (record_bytes CompactASCII (character_count s)) ∗
     byte_block (p +ₗ 33) 7 ∗ has_feature p 28)%I.

  Definition ascii_transfer e links p s := ucs_row e links p (CompactData true) ByteWidth s.

  (* The scan fills only the payload. Retain the constructor's exact
     terminator separately so either wide-transfer API can follow. *)
  Lemma ascii_prepare_storage new p s (K : loc -> iProp Σ) :
    fresh_ascii s p -∗ new_receipt token new p CompactASCII (character_count s) -∗
    (ucs_header p (CompactData true) ByteWidth (character_count s) -∗
      ascii_content (inline_data p true) s -∗
      canonical_zero (new_end p CompactASCII (character_count s)) ByteWidth -∗ K p) -∗
    ascii_receipt new p s ∗ ascii_storage s K p.
  Proof.
    iIntros "(%old & %Hlayout & [Hfeature Hlen] & Hheader & Hbytes)
      (Hp & Htype & Hlow & Hhigh & Hhash & [Hzero _] & Htoken & Hpad) Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
    iSplitL "Hp Htype Hlow Hhigh Hhash Htoken Hpad Hfeature"; first by iFrame.
    iExists old. iFrame "Hheader Hbytes". iSplit; first done.
    iIntros "Hheader Hcontents".
    iDestruct (compact_location p ByteWidth true with "Hheader Hb") as "Hloc".
    by iApply ("Hnext" with "[$Hloc $Hlen] Hcontents Hzero").
  Qed.

  Lemma ascii_transfer_storage e links new p s :
    character_count s < max_int i64 ->
    ucs_entries e links (CompactData true) -∗
    fresh_ascii s p -∗ new_receipt token new p CompactASCII (character_count s) -∗
    ascii_receipt new p s ∗ ascii_storage s (λ u, ascii_transfer e links u s) p.
  Proof.
    iIntros (Hlen) "Hentries Hfresh Hreceipt".
    iApply (ascii_prepare_storage with "Hfresh Hreceipt"). iIntros "Hheader Hcontents Hzero".
    iDestruct (canonical_zero_field with "Hzero") as "Hzero".
    iDestruct (ascii_input with "Hcontents Hzero") as "Hinput".
    rewrite /ascii_transfer /ucs_row. by iFrame.
  Qed.
End Publish.
