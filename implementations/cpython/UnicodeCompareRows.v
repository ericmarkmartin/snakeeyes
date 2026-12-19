From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeData UnicodeJoinProbe UnicodeJoinSource
  UnicodeJoinText UnicodeSourceAccess UnicodeSliceLoan UnicodeComparePlan UnicodeCompareInit
  UnicodeCompareInline.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeCharCode.

Definition uo_width_of x := class_width (ui_class x).
Definition uo_path x y := uo_select (uo_width_of x) (uo_width_of y).

Lemma uo_row_native p x s :
  uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
  uo_native (ui_payload p x) (uo_width_of x) s.
Proof.
  intros [_ [Hfit _]] Hd. split; first done. split.
  - by apply (uj_valid (ui_class x)).
  - by apply uj_representable.
Qed.

Section Rows.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition uo_entries e links x :=
    (fntbl_entry (uo_length e) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
     fntbl_entry (uo_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
     data_entries (uo_data e) links (ui_path x))%I.

  Lemma uo_row_access e links p x s R P :
    uj_text x s ->
    uo_entries e links x -∗ (□ (P -∗ uj_source p x ∗ (uj_source p x -∗ P))) -∗
    uo_access e p (ui_payload p x) (uo_width_of x) (character_count s) (P ∗ R).
  Proof.
    iIntros (Hx) "(#Hlen & #Hkind & #Hdata) #Hget".
    iAssert (□ (P ∗ R -∗ uj_source p x ∗ (uj_source p x -∗ P ∗ R)))%I as "#Hloan".
    { iIntros "!> [HP HR]". iDestruct ("Hget" with "HP") as "[Hx Hback]".
      iFrame "Hx". iIntros "Hx". iFrame "HR". by iApply "Hback". }
    iSplit.
    - iApply (unicode_access_loan with "Hloan"). by iApply (unicode_access_source with "Hkind Hdata").
    - rewrite /character_count -(proj1 Hx). iApply (uj_access with "Hloan"). by iApply uj_source_length.
  Qed.
End Rows.
