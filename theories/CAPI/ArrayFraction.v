From caesium Require Import proofmode.
From iris.bi.lib Require Import fractional.
From SnakeEyes.Iris Require Import Contract Loan LoanList LoanShape.
From SnakeEyes.CAPI Require Import PointerArray ArrayLoan HandleTable ExtendedLayout Reference.

Section Prefix.
  Context `{!refinedcG Σ}.

  (* Two read-only arguments may name a whole array and a prefix of
     that very storage. Recombination needs the unborrowed suffix too. *)
  Theorem share_prefix p q xs ys :
    pointer_array p q (xs ++ ys) ⊣⊢
      pointer_array p (q/2) xs ∗ pointer_array p (q/2) (xs ++ ys) ∗
      pointer_array (p offset{void*}ₗ length xs) (q/2) ys.
  Proof.
    iSplit.
    - iIntros "[Hwhole Hrest]". iEval (rewrite pointer_array_app) in "Hrest".
      iDestruct "Hrest" as "[Hprefix Htail]". by iFrame.
    - iIntros "(Hprefix & Hwhole & Htail)".
      iCombine "Hprefix Htail" as "Hrest". iEval (rewrite -pointer_array_app) in "Hrest".
      by iCombine "Hwhole Hrest" as "H".
  Qed.
End Prefix.

Section Array.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable resolve : binding Σ loc O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : loc -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.

  Variable q : Qp.
  Definition array arg xs := (∃ ps,contents receive arg q ps xs)%I.

  Theorem loan :
    loan_spec runtime receive hold resolve -∗
    loan_spec runtime array (list_borrowed hold) (ArrayLoan.read resolve).
  Proof.
    iIntros "#Hread !>" (arg xs w) "Ha Hw". iDestruct "Ha" as (ps) "Ha".
    iPoseProof (read_exact resolve runtime receive hold arg q ps xs w
      with "Hread Ha Hw") as "H".
    iApply (run_wand (ArrayLoan.read resolve) with "H").
    iIntros (actual) "($ & $ & Hback & $)". iIntros "Hxs". iExists ps. by iApply "Hback".
  Qed.
End Array.

Lemma layout `{!refinedcG Σ} {O} tab (hold : O -> iProp Σ) p n q xs :
  let receiver := at_pointer tab hold in
  array (λ p x,live_argument receiver p (Some x)) q (p,n) xs ⊣⊢
    ⌜n = length xs⌝ ∗ pointer_array p q (address tab <$> xs) ∗ list_borrowed hold xs.
Proof.
  intros receiver. iSplit.
  - iIntros "H". iDestruct "H" as (ps Hn) "[Ha Hxs]".
    iEval (rewrite /inputs (element_addresses tab hold)) in "Hxs".
    iDestruct "Hxs" as "[-> Hxs]". by iFrame.
  - iIntros "(%Hn & Ha & Hxs)". iExists (address tab <$> xs).
    rewrite /contents /inputs (element_addresses tab hold). by iFrame.
Qed.
