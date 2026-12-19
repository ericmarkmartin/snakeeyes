From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loan LoanList LoanShape.
From SnakeEyes.CAPI Require Import PointerArray VectorRead.

(* The count is provided separately. Even when some addresses repeat,
   every borrowed permission and the exact fraction of every cell are
   available again after the logical call. *)
Section Array.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable resolve : binding Σ loc O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : loc -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.

  Definition read : binding Σ (loc * nat) (list O).
  Proof.
    refine {| run := λ arg,run (loan_binding (read_array arg.2) (list_binding resolve)) arg.1 |}.
    iIntros (arg Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Definition contents (arg : loc * nat) q ps xs :=
    (⌜arg.2 = length xs⌝ ∗ pointer_array arg.1 q ps ∗ inputs receive ps xs)%I.
  Definition array arg xs := (∃ q ps,contents arg q ps xs)%I.

  Lemma read_exact arg q ps xs w :
    loan_spec runtime receive hold resolve -∗ contents arg q ps xs -∗ runtime w None -∗
    run read arg (λ actual, ⌜actual = xs⌝ ∗ list_borrowed hold xs ∗
      (list_borrowed hold xs -∗ contents arg q ps xs) ∗ runtime w None)%I.
  Proof.
    iIntros "#Hread (%Hcount & Hcells & Hps) Hw".
    iDestruct (big_sepL2_length with "Hps") as %Hlen.
    iPoseProof (read_array_exact with "Hcells") as "H".
    iEval (rewrite Hlen -Hcount) in "H".
    iApply (run_wand (read_array arg.2) with "H"). iIntros (values) "[-> Hcells]".
    iPoseProof (loan_each runtime receive hold resolve with "Hread") as "#Hloan".
    iApply (run_wand (list_binding resolve) with "(Hloan Hps Hw)").
    iIntros (actual) "(-> & Hxs & Hback & Hw)". iFrame. iSplit; first done.
    iIntros "Hxs". iFrame. iSplit; first done. by iApply "Hback".
  Qed.

  Theorem loan :
    loan_spec runtime receive hold resolve -∗
    loan_spec runtime array (list_borrowed hold) read.
  Proof.
    iIntros "#Hread !>" (arg xs w) "Ha Hw". iDestruct "Ha" as (q ps) "Ha".
    iPoseProof (read_exact arg q ps xs w with "Hread Ha Hw") as "H".
    iApply (run_wand read with "H"). iIntros (actual) "($ & $ & Hback & $)".
    iIntros "Hxs". iExists q,ps. by iApply "Hback".
  Qed.
End Array.
