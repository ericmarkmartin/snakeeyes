From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeJoinFrame UnicodeJoinSource UnicodeJoinProbe
  UnicodeJoinMaximum UnicodeJoinAllocate UnicodeJoinCopy UnicodeJoinRequest.

Local Open Scope Z_scope.

Definition uj_count x y := Z.of_nat (ui_count x + ui_count y).
Definition uj_class x y := join_class (ui_class x) (ui_class y).

Section Sources.
  Context `{!refinedcG Σ}.
  Implicit Types (X Y R : iProp Σ) (K : loc -> iProp Σ).

  Definition uj_sources p q x y := (uj_source p x ∗ uj_source q y)%I.

  Lemma uj_pair_values X Y left right it n m :
    uj_value X left it n -∗ uj_value Y right it m -∗
    uj_value (X ∗ Y) left it n ∗ uj_value (X ∗ Y) right it m.
  Proof.
    iIntros "#Hleft #Hright". iSplit.
    - iApply (uj_access with "[] Hleft"). iIntros "!> [HX HY]".
      iFrame "HX". iIntros "HX". by iFrame.
    - iApply (uj_access with "[] Hright"). iIntros "!> [HX HY]".
      iFrame "HY". iIntros "HY". by iFrame.
  Qed.

  Lemma uj_measure_pair e p q x y R (more : nat -> nat -> iProp Σ) :
    fntbl_entry (uj_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    uj_sources p q x y -∗
    (uj_sources p q x y -∗ if decide (uj_count x y > max_int i64)
      then uj_report e R else more (ui_count x) (ui_count y)) -∗
    uj_measure e p q R more.
  Proof.
    iIntros "#Hlen Hsrc Hnext".
    iPoseProof (uj_source_length _ p x with "Hlen") as "#Hleft".
    iPoseProof (uj_source_length _ q y with "Hlen") as "#Hright".
    iDestruct (uj_pair_values with "Hleft Hright") as "[#Hx #Hy]".
    iExists (uj_sources p q x y), (ui_count x), (ui_count y). by iFrame "Hx Hy ∗".
  Qed.

  Lemma uj_fresh_pair e ascii kind p q x y R K (failure : iProp Σ) (success : loc -> iProp Σ) :
    uj_read_api e ascii kind -∗ uj_sources p q x y -∗
    uj_allocate (uj_new e) (uj_count x y) (uj_class x y) failure success -∗
    ((uj_sources p q x y -∗ failure -∗ R) ∧
     (∀ r, ⌜r ≠ NULL_loc⌝ -∗ uj_sources p q x y -∗ success r -∗
       uj_both e r p q (ui_count x) (ui_count y) (K r))) -∗
    uj_fresh e p q (ui_count x) (ui_count y) R K.
  Proof.
    iIntros "#Hread Hsrc Hmake Hnext".
    iPoseProof (uj_source_limit _ _ _ p x with "Hread") as "#Hleft".
    iPoseProof (uj_source_limit _ _ _ q y with "Hread") as "#Hright".
    iDestruct (uj_pair_values with "Hleft Hright") as "[#Hx #Hy]".
    iExists (uj_sources p q x y), (ui_class x), (ui_class y), failure, success.
    by iFrame "Hx Hy ∗".
  Qed.
End Sources.
