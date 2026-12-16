From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Increment CountWord
  IntegerCell BufferStorage UnicodeClass UnicodeUnit UnicodeData UnicodeRecord UnicodeExtent
  UnicodeNewFrame UnicodeAllocatedRows UCS4Header UCS4ASCII UTF8ViewFrame UTF8ViewFields
  UTF8FillRows FromWideWord FromWideShortcut FromWideEntry FromWideClass FromWideFill
  FromWideStorage FromWideNew Latin1Bytes Latin1Clients.

Local Open Scope Z_scope.

Definition contains_latin (data : list byte) := ∃ b, b ∈ data ∧ 128 ≤ byte_val b.

Lemma latin_regular data :
  (2 ≤ length data)%nat -> fw_regular (latin_text data).
Proof.
  destruct data as [|b data]; first by simpl; lia.
  intros Hlen. rewrite /latin_text fmap_cons /fw_regular /fw_hit /character_count
    length_cons length_fmap bool_decide_false; first done. simpl in Hlen. lia.
Qed.

Lemma latin_storage data :
  contains_latin data -> fw_class (latin_text data) = CompactLatin.
Proof.
  intros (b & Hin & Hb).
  have Hpeak : wide_peak (latin_text data) < 256.
  { clear Hin. induction data as [|v data IH]; first done.
    change (Z.max (byte_val v) (wide_peak (latin_text data)) < 256).
    have := ASCIIMask.byte_in_range v. lia. }
  have [_ Hmax] := wide_peak_bound _ (latin_valid data).
  rewrite Forall_fmap Forall_forall in Hmax. specialize (Hmax b Hin).
  change (byte_val b ≤ wide_peak (latin_text data)) in Hmax.
  rewrite /fw_class /storage_for. rewrite decide_False; last lia.
  by rewrite decide_True.
Qed.

Section Receipt.
  Context `{!refinedcG Σ}.

  (* The length field already bounds the 40-byte prefix. Add the
     actual length and pointer cells cleared by PyUnicode_New to
     recover the full compact header bound. *)
  Lemma open_empty_cache h path width n :
    ucs_header h path width n -∗ clear_cache h -∗ cache_record h path width n NULL_loc 0.
  Proof.
    iIntros "Hheader Hcache".
    iAssert (loc_in_bounds h 56) as "#Hb".
    { iDestruct "Hheader" as "[_ [#Hprefix _]]".
      iDestruct "Hcache" as "[(_ & %iv & %Hv & Hlen_raw) [_ Hptr_raw]]".
      iDestruct (heap_mapsto_loc_in_bounds with "Hlen_raw") as "#Hlen".
      iDestruct (heap_mapsto_loc_in_bounds with "Hptr_raw") as "#Hptr".
      rewrite (val_to_Z_length _ _ _ Hv) val_of_loc_n_length.
      iApply (loc_in_bounds_split h 48 8). iFrame "Hptr".
      iApply (loc_in_bounds_split h 40 8). by iFrame "Hprefix Hlen". }
    iFrame "Hheader". by rewrite -view_cache_empty; iFrame "Hcache Hb".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition latin_receipt new p n :=
    (⌜has_layout_loc p void*⌝ ∗ object_type p (nu_type new) ∗ low_count p 1 ∗ upper_half p ∗
      integer_field (p +ₗ 24) i64 (-1) ∗ canonical_zero (new_end p CompactLatin n) ByteWidth ∗
      token ObjectDomain p (record_bytes CompactLatin n) ∗ byte_block (p +ₗ 33) 7)%I.

  Lemma from_wide_latin_row new h data :
    contains_latin data ->
    new_receipt token new h (fw_class (latin_text data)) (character_count (latin_text data)) -∗
    fw_row (latin_text data) h -∗
    latin_receipt new h (Z.of_nat (length data)) ∗ view_receiver h true ∗
      cache_record h (CompactData false) ByteWidth (Z.of_nat (length data)) NULL_loc 0 ∗
      latin_source h (CompactData false) 1 data.
  Proof.
    intros Hlatin. rewrite /new_receipt /initialized_trailer /fw_row /fw_payload
      /fw_path /fw_width (latin_storage _ Hlatin) latin_text_count.
    iIntros "(%Hp & Htype & Hlo & Hhi & Hhash & [Hzero Hcache] & Htoken & Hpad)
      (_ & Hreceiver & Hheader & Hdata)".
    iSplitL "Htype Hlo Hhi Hhash Hzero Htoken Hpad".
    { rewrite /latin_receipt. by iFrame. }
    iSplitL "Hreceiver"; first done.
    iSplitR "Hdata"; first by iApply (open_empty_cache with "Hheader Hcache").
    by rewrite /latin_source scan_encoding.
  Qed.
End Receipt.
