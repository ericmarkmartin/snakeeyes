From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Payload FeatureSizes
  ASCIIMask ASCIIStorage CompactASCII UnicodeClass UnicodeData UnicodeUnit UnicodeRecord UnicodeInline
  UnicodeRows UnicodeAllocatedRows UCS4ASCII UCS4Input UCS4Header WideCharCode
  WideCharFrame WideCharCheck WideCharStorage WideCharWorker WideCharRow.

Local Open Scope Z_scope.

Section ASCII.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The scanner supplied the payload bytes. PyUnicode_New supplied
     the trailing zero. Recombine the two adjacent ranges. *)
  Lemma ascii_wchar_input p s :
    ascii_content (inline_data p true) s -∗
    canonical_zero (new_end p CompactASCII (character_count s)) ByteWidth -∗
    ⌜valid_text s⌝ ∗ wchar_input (inline_data p true) ByteWidth s.
  Proof.
    iIntros "(%bs & %Heq & Hbytes) [_ Hzero]". subst s.
    iSplit.
    { iPureIntro. apply Forall_fmap, Forall_forall. intros b _.
      have Hb := byte_in_range b. change (0 ≤ byte_val b ≤ 1114111). lia. }
    iSplit.
    { iPureIntro. split; first by apply has_layout_loc_1.
      apply Forall_fmap, Forall_forall. intros b _.
      have Hb := byte_in_range b. change (0 ≤ byte_val b ≤ 255). lia. }
    iExists 1%Qp. rewrite scan_encoding /terminated native_split. by iFrame.
  Qed.

  Definition ascii_wchar e links p s := wc_row e links p (CompactData true) ByteWidth s.

  Lemma ascii_wchar_storage e links new p s :
    character_count s < max_int i64 ->
    fntbl_entry (wc_length e) impl_unicode_get_widechar_size -∗
    wc_entries e links (CompactData true) ByteWidth -∗
    fresh_ascii s p -∗ new_receipt token new p CompactASCII (character_count s) -∗
    ascii_receipt token new p s ∗ ascii_storage s (λ u, ascii_wchar e links u s) p.
  Proof.
    iIntros (Hbound) "#Hlen #Hentries Hfresh Hreceipt".
    iApply (ascii_prepare_storage with "Hfresh Hreceipt"). iIntros "[Hloc Hn] Hcontents Hzero".
    iDestruct (ascii_wchar_input with "Hcontents Hzero") as "[%Hvalid Hinput]".
    rewrite /ascii_wchar /wc_row. iSplit; first done. iFrame "Hlen Hn Hloc Hinput".
    by iModIntro.
  Qed.

  (* Borrow the type evidence needed for both calls, returning the
     constructor's ticket, type evidence and reference count together. *)
  Lemma ascii_status new p s :
    ascii_receipt token new p s -∗
    wc_status p (Some true) ∗ (wc_status p (Some true) -∗ ascii_receipt token new p s).
  Proof.
    iIntros "(Hp & Ht & Hlow & Hhigh & Hhash & Hticket & Hpad & %t & %flags &
      %Hflag & Hobj & Hflags)".
    iDestruct (field_bounds with "Hobj") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _]. change (1 ≤ p.2) in Hlo.
    iSplitL "Hobj Hflags".
    { iExists t, flags. iFrame. iPureIntro. split; [lia|done]. }
    iIntros "(%u & %other & [_ %Hbit] & Hobj & Hflags)".
    iFrame "Hp Ht Hlow Hhigh Hhash Hticket Hpad". iExists u, other. by iFrame.
  Qed.
End ASCII.
