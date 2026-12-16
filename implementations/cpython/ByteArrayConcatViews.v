From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import MemCopyModel ByteArrayCopyLoan
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease
  ByteArrayConcatSpan ByteArrayConcatOutput.

Local Open Scope Z_scope.

Section Views.
  Context `{!refinedcG Σ}.
  Implicit Types (xs ys : list byte) (C Q : iProp Σ).

  (* A pair of stable source spans. The exact addresses and read
     fractions travel back into their descriptors, even when aliased.
     C is the state the caller recovers after both releases. *)
  Definition ac_views e s xs ys C :=
    (∃ first second,
      ac_span (ac_va s) first xs ∗ ac_span (ac_vb s) second ys ∗
      (ac_span (ac_va s) first xs -∗ ac_span (ac_vb s) second ys -∗
        ∀ Q, (C -∗ Q) -∗ ac_done e s Q))%I.

  Lemma ac_measure_views e s xs ys C :
    ac_views e s xs ys C -∗
    ac_length (ac_va s) (Z.of_nat (length xs)) ∗ ac_length (ac_vb s) (Z.of_nat (length ys)) ∗
    (ac_length (ac_va s) (Z.of_nat (length xs)) -∗ ac_length (ac_vb s) (Z.of_nat (length ys)) -∗
      ac_views e s xs ys C).
  Proof.
    iIntros "(%first & %second & [Hx Ha] & [Hy Hb] & Hnext)".
    iFrame "Hx Hy". iIntros "Hx Hy". iExists first,second. by iFrame.
  Qed.

  Lemma ac_finish_views e s xs ys C Q :
    ac_views e s xs ys C -∗ (C -∗ Q) -∗ ac_done e s Q.
  Proof.
    iIntros "(%first & %second & Ha & Hb & Hnext) HQ".
    by iApply ("Hnext" with "Ha Hb HQ").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma ac_fill_views e s p xs ys C Q :
    fntbl_entry (ac_copy e) memcpy_body -∗ ac_views e s xs ys C -∗
    (C -∗ copied_array token p (xs ++ ys) -∗ Q) -∗
    ac_fill token e s p (length xs) (length ys) Q.
  Proof.
    iIntros "Hcopy Hviews Hpost". rewrite /ac_fill.
    destruct (decide (length xs + length ys = 0)%nat) as [Hz|Hnz].
    - have Hempty : (xs ++ ys)%list = [] by apply length_zero_iff_nil; rewrite length_app.
      rewrite Hempty. iIntros "Hrow". iApply (ac_finish_views with "Hviews").
      iIntros "HC". by iApply ("Hpost" with "HC Hrow").
    - iDestruct "Hviews" as (first second) "(Ha & Hb & Hclose)".
      iExists first, second, xs, ys. iFrame "Hcopy Ha Hb". iSplit; first done.
      iIntros "Hrow Ha Hb". iApply ("Hclose" with "Ha Hb").
      iIntros "HC". by iApply ("Hpost" with "HC Hrow").
  Qed.
End Views.
