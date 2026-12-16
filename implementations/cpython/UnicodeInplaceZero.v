From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import CharKind MemoryGC UnicodeState UnicodeUnit UnicodeRecord
  UnicodePartition UnicodeMoveFrame UnicodeInplaceMath UnicodeInplaceFields UnicodeInplaceProbe
  UnicodeInplaceFinish UnicodeInplaceImage.
Require SnakeEyes.CPython.UnicodeWriteCode SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope Z_scope.

Section Zero.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uin_open_buffer r width n old raw :
    0 < n -> resized (max_int i64) (Some old) (uin_sizeof width n) raw ->
    uin_buffer token r raw -∗
    unit_address r width n ↦|it_layout (unit_type width)| ∗
      (canonical_zero (unit_address r width n) width -∗
       ∃ out, ⌜uin_image width n old out⌝ ∗ uin_buffer token r out).
  Proof.
    iIntros (Hn Hresize) "[[%Hr Htoken] Hbytes]".
    destruct (uin_image_split _ _ _ _ Hn Hresize) as
      (payload & tail & Hraw & Hlength & Htail & Hprefix). subst raw.
    rewrite heap_mapsto_app Hlength -unit_offset.
    iDestruct "Hbytes" as "[Hbytes Htail]".
    iSplitL "Htail".
    { rewrite -(aligned_block _ _ (uin_zero_aligned _ _ _ Hr)).
      iExists tail. by iFrame. }
    iIntros "[_ Hz]". iExists (payload ++ i2v 0 (unit_type width)).
    iSplit; first by iPureIntro; exists payload.
    rewrite /uin_buffer /owned_block !length_app Htail i2v_length.
    rewrite heap_mapsto_app Hlength -unit_offset. by iFrame.
  Qed.

  Lemma uin_write_zero e p bits width n old r raw R :
    0 < n -> kind_bits bits = unit_kind width ->
    resized (max_int i64) (Some old) (uin_sizeof width n) raw ->
    fntbl_entry (um_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    fntbl_entry (um_write e) UnicodeWriteCode.impl_PyUnicode_WRITE -∗
    state_byte p bits -∗ uin_buffer token r raw -∗
    (∀ out, ⌜uin_image width n old out⌝ -∗ state_byte p bits -∗
      uin_buffer token r out -∗ R) -∗ uin_terminate e p r n R.
  Proof.
    iIntros (Hn Hkind Hresize) "Hkind Hwrite Hstate Hbuf Hnext".
    iDestruct (uin_open_buffer _ _ _ _ _ Hn Hresize with "Hbuf") as "[Hz Hclose]".
    iExists (state_byte p bits), width. iFrame "Hstate Hwrite Hz".
    iSplitL "Hkind".
    { rewrite -Hkind. iApply (uin_kind with "[] Hkind"). iApply state_access_byte. }
    iIntros "Hstate Hz". iDestruct ("Hclose" with "Hz") as "(%out & %Himage & Hbuf)".
    by iApply ("Hnext" with "[] Hstate Hbuf").
  Qed.
End Zero.
