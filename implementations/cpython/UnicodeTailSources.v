From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeJoinSource UnicodeTailSpan.

Section Sharing.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition ut_sources p q x y P :=
    ((□ (P -∗ uj_source p x ∗ (uj_source p x -∗ P))) ∗
     (□ (P -∗ uj_source q y ∗ (uj_source q y -∗ P))) ∗
     ut_borrow p q x y P)%I.

  Lemma ut_distinct p q x y :
    ⊢ ut_sources p q x y (uj_source p x ∗ uj_source q y).
  Proof.
    iSplit.
    { iIntros "!> [Hp Hq]". iFrame "Hp". iIntros "Hp". by iFrame. }
    iSplit.
    { iIntros "!> [Hp Hq]". iFrame "Hq". iIntros "Hq". by iFrame. }
    iIntros "!> [(%Hx & Ha & Hb & Hc & Hl) (%Hy & Hd & He & Hf & Hr)]".
    iExists (ui_share x), (ui_share y). iFrame "Hl Hr". iIntros "Hl Hr". by iFrame.
  Qed.

  (* The two arguments of memcmp may be the very same bytes. Lent
     half-shares recombine to the exact original payload on return. *)
  Lemma ut_alias p x : ⊢ ut_sources p p x x (uj_source p x).
  Proof.
    iSplit; first by iIntros "!> H"; iFrame "H"; iIntros "$".
    iSplit; first by iIntros "!> H"; iFrame "H"; iIntros "$".
    iIntros "!> (%Hx & Ha & Hb & Hc & [Hl Hr])".
    iExists (ui_share x / 2)%Qp, (ui_share x / 2)%Qp. iFrame "Hl Hr". iIntros "Hl Hr".
    iFrame "Ha Hb Hc". iSplit; first done. by iSplitL "Hl".
  Qed.
End Sharing.
