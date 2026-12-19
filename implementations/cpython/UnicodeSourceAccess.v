From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeData UnicodeJoinProbe UnicodeJoinSource
  UnicodeRegisters.
Require SnakeEyes.CPython.UnicodeCharCode.

Section Source.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Lemma unicode_access_loan kind get p width data P R :
    (□ (P -∗ R ∗ (R -∗ P))) -∗
    unicode_access kind get p width data R -∗ unicode_access kind get p width data P.
  Proof.
    iIntros "#Hborrow [#Hkind #Hdata]". iSplit.
    - by iApply (uj_access with "Hborrow Hkind").
    - iIntros "!>" (Φ) "HP Hnext". iDestruct ("Hborrow" with "HP") as "[HR Hback]".
      iApply ("Hdata" with "HR"). iIntros "HR". by iApply ("Hnext" with "(Hback HR)").
  Qed.

  Lemma unicode_access_source kind get links p x :
    fntbl_entry kind UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    data_entries get links (ui_path x) -∗
    unicode_access kind get p (class_kind (ui_class x)) (ui_payload p x) (uj_source p x).
  Proof.
    iIntros "#Hkind #Hdata". iSplit.
    - iIntros "!>" (Φ) "(%Hshape & Hsize & Hstate & Hrest) Hnext".
      have [_ [Hk _]] := Hshape.
      iPoseProof (uj_width _ _ _ _ Hk with "Hkind") as "#Hget".
      iApply ("Hget" with "Hstate"). iIntros (v Hv) "Hstate".
      iApply ("Hnext" with "[] [Hsize Hstate Hrest]"); first done. by iFrame.
    - iIntros "!>" (Φ) "(%Hshape & Hsize & Hstate & Hfields & Hraw) Hnext".
      iPoseProof (uj_data _ _ p (ui_bits x) _ with "Hdata") as "#Hget".
      iApply ("Hget" with "[$Hstate $Hfields]"). iIntros "[Hstate Hfields]".
      iApply "Hnext". by iFrame.
  Qed.
End Source.
