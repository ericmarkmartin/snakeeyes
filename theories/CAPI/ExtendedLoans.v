From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Evaluation VectorArguments ExtendedStages ExtendedArguments.
From SnakeEyes.Iris Require Import Contract OperatorPhase Loan LoanList LoanShape
  ExtendedInputs ExtendedLoans ExtendedBinding.
From SnakeEyes.CAPI Require Import Reference Evaluation VectorLoan ArrayLoan.

(* The precondition identifies each signed count with an exact list
   length. The binding is used only at such calls. The keyword count
   measures pairs, so reading the array requires twice as many cells. *)
Definition size (v : val) := Z.to_nat (default 0 (val_to_Z v i32)).
Definition prepare a : bundle loc loc (loc * nat) :=
  (basic a,((args a,size (nargs a)),(kws a,(2 * size (nkws a))%nat),
    (defs a,size (ndefs a))),(kwdefs a,closed a)).

Lemma layout {O} a (p : parameters O) :
  counts a p ->
  size (nargs a) = length (vector_positional (arguments p)) ∧
  (2 * size (nkws a))%nat = length (interleave (vector_keywords (arguments p))) ∧
  size (ndefs a) = length (defaults p).
Proof.
  intros (Hpos & Hkeys & Hdefs).
  rewrite /size Hpos Hkeys Hdefs interleave_length /= !Nat2Z.id. done.
Qed.

Section Array.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable resolve : binding Σ loc O.
  Variable optional : binding Σ loc (option O).
  Local Notation live := (live_argument receiver).
  Local Notation cell := (λ p x,live p (Some x)).
  Local Notation block := (ArrayLoan.array cell).
  Local Notation incoming := (receive (extended_input receiver)).
  Local Notation valid := (λ a (x : request O),counts a x.2).

  Definition entry := ExtendedLoans.entry prepare resolve optional (ArrayLoan.read resolve).

  Lemma block_equiv p n xs :
    n = length xs -> Evaluation.array receiver p xs ⊣⊢ block (p,n) xs.
  Proof.
    intros ->. iSplit; iIntros "H"; iDestruct "H" as (q ps) "H"; iExists q,ps.
    - iSplit; first done. iExact "H".
    - by iDestruct "H" as "[_ $]".
  Qed.

  Lemma inputs a x :
    incoming a x ⊣⊢
    ⌜valid a x⌝ ∗ raw receiver live block (prepare a) (flatten x).
  Proof.
    iSplit.
    - iIntros "(%Hcount & [Hco HgHl] & Ha & Hk & Hd & Hkd & Hcl)".
      iDestruct "HgHl" as "[Hg Hl]". destruct (layout _ _ Hcount) as (Ha & Hk & Hd).
      iEval (rewrite (block_equiv _ _ _ Ha)) in "Ha".
      iEval (rewrite (block_equiv _ _ _ Hk)) in "Hk".
      iEval (rewrite (block_equiv _ _ _ Hd)) in "Hd".
      iSplit; first done. by iFrame.
    - iIntros "[%Hcount [[[[Hco Hg] Hl] [[Ha Hk] Hd]] [Hkd Hcl]]]".
      destruct (layout _ _ Hcount) as (Ha & Hk & Hd).
      iEval (rewrite -(block_equiv _ _ _ Ha)) in "Ha".
      iEval (rewrite -(block_equiv _ _ _ Hk)) in "Hk".
      iEval (rewrite -(block_equiv _ _ _ Hd)) in "Hd".
      iSplit; first done. by iFrame.
  Qed.

  Theorem implement :
    loan_spec runtime receiver hold resolve -∗
    loan_spec runtime live (accepted_ref hold) optional -∗
    loan_spec runtime incoming (resources hold) entry.
  Proof.
    iIntros "#Hresolve #Hoptional".
    iApply (ExtendedLoans.implement prepare resolve optional (ArrayLoan.read resolve)
      runtime hold receiver live block incoming valid inputs with "Hresolve Hoptional []").
    iApply ArrayLoan.loan. by iApply nonnull_loan.
  Qed.
End Array.
