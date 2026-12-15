From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loan.

Section Lists.
  Context {Σ : gFunctors} {Handle A : Type}.
  Variable read : binding Σ Handle A.

  Fixpoint run_each (handles : list Handle) (Φ : list A -> iProp Σ) : iProp Σ :=
    match handles with
    | [] => Φ []
    | p :: rest => run read p (λ x, run_each rest (λ xs, Φ (x :: xs)))
    end.

  Definition list_binding : binding Σ (list Handle) (list A).
  Proof.
    refine {| run := run_each |}. intros handles. induction handles as [|p ps IH].
    - iIntros (Φ Ψ) "H Hk". by iApply "Hk".
    - iIntros (Φ Ψ) "H Hk". iApply (run_wand read with "H"). iIntros (x) "H".
      iApply (IH with "H"). iIntros (xs) "H". by iApply "Hk".
  Defined.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : Handle -> A -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable address : A -> Handle.

  Definition list_received xs := ([∗ list] x ∈ xs, receive (address x) x)%I.
  Definition list_borrowed xs := ([∗ list] x ∈ xs, borrow x)%I.

  (* Resolve each occurrence, including duplicate handles. Reassemble
     every occurrence after the callback with the original restoring
     wands, with no injectivity assumption on address. *)
  Lemma loan_list xs w :
    loan_spec runtime receive borrow read -∗ list_received xs -∗ runtime w None -∗
    run list_binding (address <$> xs) (λ actual, ⌜actual = xs⌝ ∗ list_borrowed xs ∗
      (list_borrowed xs -∗ list_received xs) ∗ runtime w None)%I.
  Proof.
    induction xs as [|x xs IH].
    - iIntros "_ Hnil Hw". iFrame. iSplit; first done. iIntros "$".
    - iIntros "#Hread [Hx Hxs] Hw".
      iApply (run_wand read with "(Hread Hx Hw)"). iIntros (value) "(-> & Hx & Hclose & Hw)".
      iPoseProof (IH with "Hread Hxs Hw") as "H".
      iApply (run_wand list_binding with "H"). iIntros (rest) "(-> & Hxs & Hrest & Hw)".
      rewrite /list_borrowed /list_received !big_sepL_cons. iFrame. iSplit; first done.
      iIntros "[Hx Hxs]". iSplitL "Hx Hclose"; [by iApply "Hclose"|by iApply "Hrest"].
  Qed.
End Lists.
