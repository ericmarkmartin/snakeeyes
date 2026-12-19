From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeClass UnicodeData
  UnicodeJoinProbe UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  UnicodeSourceAccess UnicodeIndexedSource UnicodeTailFrame UnicodeTailLoad UnicodeTailRead UnicodeTailBody.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeCharCode
  SnakeEyes.CPython.UnicodeReadCode.

Local Open Scope Z_scope.

Section Rows.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition ut_entries e links x :=
    (fntbl_entry (ut_length e) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
     fntbl_entry (ut_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
     data_entries (ut_data e) links (ui_path x) ∗
     fntbl_entry (ut_read e) UnicodeReadCode.impl_PyUnicode_READ)%I.

  Lemma ut_lend e p x s P R :
    (□ (P -∗ R ∗ (R -∗ P))) -∗ ut_view e p x s R -∗ ut_view e p x s P.
  Proof.
    iIntros "#Hborrow (#Hlen & Haccess & #Hread)".
    iSplit; first by iApply (uj_access with "Hborrow Hlen").
    iSplit.
    - by iApply (unicode_access_loan with "Hborrow Haccess").
    - iIntros "!>" (kv iv i a Hkv Hiv Hi Hlookup).
      iApply (uj_access with "Hborrow"). by iApply "Hread".
  Qed.

  (* Length and state belong to the same source row as the bytes.
     The result gives back the exact payload fraction at every read. *)
  Lemma ut_view_source e links p x s :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    ut_entries e links x -∗ ut_view e p x s (uj_source p x).
  Proof.
    iIntros (Hx Hd) "(#Hlen & #Hkind & #Hdata & #Hread)".
    iSplit.
    { rewrite /character_count -(proj1 Hx). by iApply uj_source_length. }
    iSplit.
    - by iApply (unicode_access_source with "Hkind Hdata").
    - by iApply (unicode_indexed_source _ _ _ _ Hx Hd with "Hread").
  Qed.
End Rows.
