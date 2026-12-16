From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeClass UnicodeMaximum UnicodeData UnicodeJoinFrame
  UnicodeJoinProbe UnicodeJoinSource UnicodeCopyFrame UnicodeCopyRegisters UnicodeMoveProbe
  UnicodeInplaceRead UnicodeSubtypeSource.
Require SnakeEyes.CPython.UnicodeCharCode SnakeEyes.CPython.ContainerCode.

Local Open Scope Z_scope.

Section Read.
  Context `{!refinedcG Σ}.

  Lemma us_length api p c s d :
    fntbl_entry api ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    reads_size (us_text p c s d) (call_ptr api p) (character_count s).
  Proof.
    iIntros "#Hfn !>" (Φ) "(%Hfit & Hview & Hlen & Hdata) Hnext".
    iAssert (loc_in_bounds p 40) as "#Hb".
    { iDestruct "Hview" as "[[#Hb _] _]". by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    iPoseProof (um_length_word api p (character_count s) with "Hfn") as "#Hread".
    iApply ("Hread" with "[$Hb $Hlen]"). iIntros (v Hv) "[_ Hlen]".
    by iApply ("Hnext" with "[] [$Hview $Hlen $Hdata]").
  Qed.

  Lemma us_maximum u ascii kind p c s d :
    uj_read_api u ascii kind -∗
    uj_value (us_text p c s d) (call_ptr (uj_max u) p) u32 (class_limit c).
  Proof.
    iIntros "(_ & Hmax & Hascii & Hkind)".
    iApply (uj_maximum_from _ _ _ _ (us_bits c) _ _ with "[] Hmax Hascii Hkind");
      [by destruct c|by destruct c|iApply us_text_access].
  Qed.

  (* The copy returns the entire data.any pointer word and state
     byte. The old object may lose its last reference immediately. *)
  Lemma us_copy_view e links p c d :
    fntbl_entry (cc_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    data_entries (cc_data e) links (IndirectData d) -∗
    cc_view e p (class_kind c) d (us_view p c d).
  Proof.
    iIntros "Hkind Hdata". iSplitL "Hkind".
    - iApply (uj_width_from _ _ (us_bits c) with "[] Hkind");
        [by destruct c|iApply us_view_access].
    - iApply (read_uin_data _ _ p (us_bits c) _ _ with "Hdata []");
        [by destruct c|iApply us_state_access].
  Qed.
End Read.
