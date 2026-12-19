From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinProbe UnicodeJoinSource UnicodeJoinText
  UnicodeSliceLoan UnicodeNativeRead UnicodeLocalRead.
Require SnakeEyes.CPython.UnicodeReadCode.

Section Rows.
  Context `{!refinedcG Σ}.

  (* Lend a readable fraction of a source row to the extracted
     PyUnicode_READ at any in-range code point index. *)
  Lemma unicode_indexed_source api p x s :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    fntbl_entry api UnicodeReadCode.impl_PyUnicode_READ -∗
    unicode_indexed api p x s (uj_source p x).
  Proof.
    iIntros ([_ [Hfit Hbytes]] Hd). iIntros "#Hread !>" (kv iv i a Hkv Hiv Hi Hlookup).
    iApply (uj_access _ (ui_payload p x ↦{ui_share x} ui_bytes x) with "[] []").
    - iIntros "!> (%Hshape & Hsize & Hstate & Hfields & Hraw)". iFrame "Hraw".
      iIntros "Hraw". by iFrame.
    - rewrite Hbytes. by iApply (read_native_fetch _ _ _ _ _ _ _ _ _ Hd Hkv Hiv Hi Hlookup
        (uj_representable _ _ Hfit) with "Hread").
  Qed.
End Rows.
