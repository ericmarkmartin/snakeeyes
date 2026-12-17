From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeClass UnicodeData
  UnicodeJoinProbe UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  UnicodeNativeRead UnicodeTailFrame UnicodeTailLoad UnicodeTailRead UnicodeTailBody.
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
    iIntros "#Hborrow (#Hlen & [#Hkind #Hdata] & #Hread)".
    iSplit; first by iApply (uj_access with "Hborrow Hlen").
    iSplit.
    - iSplit; first by iApply (uj_access with "Hborrow Hkind").
      iIntros "!>" (Φ) "HP Hnext". iDestruct ("Hborrow" with "HP") as "[HR Hback]".
      iApply ("Hdata" with "HR"). iIntros "HR". by iApply ("Hnext" with "(Hback HR)").
    - iIntros "!>" (kv iv i a Hkv Hiv Hi Hlookup).
      iApply (uj_access with "Hborrow"). by iApply "Hread".
  Qed.

  (* Length and state belong to the same source row as the bytes.
     The result gives back the exact payload fraction at every read. *)
  Lemma ut_view_source e links p x s :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    ut_entries e links x -∗ ut_view e p x s (uj_source p x).
  Proof.
    iIntros ([Hn [Hfit Hbytes]] Hd) "(#Hlen & #Hkind & #Hdata & #Hread)".
    iSplit.
    { rewrite /character_count -Hn. by iApply uj_source_length. }
    iSplit.
    - iSplit.
      + iIntros "!>" (Φ) "(%Hshape & Hsize & Hstate & Hrest) Hnext".
        have [_ [Hk _]] := Hshape.
        iPoseProof (uj_width _ _ _ _ Hk with "Hkind") as "#Hget".
        iApply ("Hget" with "Hstate"). iIntros (v Hv) "Hstate".
        iApply ("Hnext" with "[] [Hsize Hstate Hrest]"); first done. by iFrame.
      + iIntros "!>" (Φ) "(%Hshape & Hsize & Hstate & Hfields & Hraw) Hnext".
        iPoseProof (uj_data _ _ p (ui_bits x) _ with "Hdata") as "#Hget".
        iApply ("Hget" with "[$Hstate $Hfields]"). iIntros "[Hstate Hfields]".
        iApply "Hnext". by iFrame.
    - iIntros "!>" (kv iv i a Hkv Hiv Hi Hlookup).
      iApply (uj_access _ (ui_payload p x ↦{ui_share x} ui_bytes x) with "[] []").
      + iIntros "!> (%Hshape & Hsize & Hstate & Hfields & Hraw)". iFrame "Hraw".
        iIntros "Hraw". by iFrame.
      + rewrite Hbytes. by iApply (read_native_fetch _ _ _ _ _ _ _ _ _ Hd Hkv Hiv Hi Hlookup
          (uj_representable _ _ Hfit) with "Hread").
  Qed.
End Rows.
