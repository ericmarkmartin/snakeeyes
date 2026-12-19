From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Evaluation VectorArguments ExtendedStages ExtendedArguments.
From SnakeEyes.Iris Require Import Contract Loan OperatorPhase ExtendedInputs ExtendedLoans.
From SnakeEyes.CAPI Require Import Reference PointerArray Evaluation VectorLoan HandleTable
  ExtendedLoans ExtendedLayout ArrayFraction.

(* Index the existing adapter by fractions for the three arrays.
   The fractions are proof parameters, absent from the call and the
   assembly. The loans return the very same fractions on every exit. *)
Record shares := Shares {
  positional : Qp;
  keywords : Qp;
  defaults_share : Qp
}.

Section Inputs.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable q : shares.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation live := (live_argument receiver).
  Local Notation cell := (λ p x,live p (Some x)).
  Local Notation block := (ArrayFraction.array cell).

  Definition input a (x : request O) :=
    (⌜counts a x.2⌝ ∗ raw_with receiver live (block (positional q))
      (block (keywords q)) (block (defaults_share q)) (prepare a) (flatten x))%I.

  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable resolve : binding Σ loc O.
  Variable optional : binding Σ loc (option O).

  Theorem loan :
    loan_spec runtime receiver hold resolve -∗
    loan_spec runtime live (accepted_ref hold) optional -∗
    loan_spec runtime input (resources hold) (ExtendedLoans.entry resolve optional).
  Proof.
    iIntros "#Hresolve #Hoptional".
    iPoseProof (nonnull_loan runtime hold receiver resolve with "Hresolve") as "#Hcell".
    iApply (Iris.ExtendedLoans.implement_with prepare resolve optional
      (ArrayLoan.read resolve) runtime hold receiver live (block (positional q))
      (block (keywords q)) (block (defaults_share q)) input
      (λ a x,counts a x.2) (λ _ _,reflexivity _)
      with "Hresolve Hoptional [] [] []"); by iApply ArrayFraction.loan.
  Qed.
End Inputs.

Section Layout.
  Context `{!refinedcG Σ} {O : Type}.
  Variable tab : table O.
  Variable q : shares.
  Variable hold : O -> iProp Σ.
  Local Notation receiver := (at_pointer tab hold).
  Local Notation ptr := (address tab).

  Definition words a (x : request O) :=
    let p := x.2 in let v := arguments p in
    (⌜positions tab a x⌝ ∗
      pointer_array (args a) (positional q) (ptr <$> vector_positional v) ∗
      pointer_array (kws a) (keywords q) (ptr <$> interleave (vector_keywords v)) ∗
      pointer_array (defs a) (defaults_share q) (ptr <$> defaults p))%I.

  Theorem layout a x :
    input q receiver a x ⊣⊢ words a x ∗ resources hold x.
  Proof.
    rewrite /input /raw_with /ExtendedLoans.prepare /flatten /Loan.pair_resources.
    cbn [fst snd].
    rewrite !(ArrayFraction.layout tab hold) !nullable_pointer /words /positions
      /resources /EvalInputs.resources.
    iSplit.
    - iIntros "(%Hn & [[[[[%Hco Hco] [%Hg Hg]] [%Hl Hl]]
        [[[_ [Hpos Ha]] [_ [Hkeys Hk]]] [_ [Hds Hd]]]] [[%Hkd Hkd] [%Hcl Hcl]]])".
      iFrame. by iPureIntro.
    - iIntros "([%Hc [Hpos [Hkeys Hds]]] & [Hco [Hg Hl]] & Ha & Hk & Hd & Hkd & Hcl)".
      destruct Hc as (Hn & Hco & Hg & Hl & Hkd & Hcl).
      destruct (ExtendedLoans.layout _ _ Hn) as (Hpos & Hkeys & Hds).
      by iFrame.
  Qed.

  Lemma forget a x : words a x -∗ ExtendedLayout.words tab a x.
  Proof.
    iIntros "($ & Ha & Hk & Hd)". iSplitL "Ha"; first by iExists (positional q).
    iSplitL "Hk"; [by iExists (keywords q)|by iExists (defaults_share q)].
  Qed.
End Layout.

Section Forget.
  Context `{!refinedcG Σ} {O : Type}.
  Variable tab : table O.
  Lemma unpack a x :
    ExtendedLayout.words (Σ:=Σ) tab a x -∗ ∃ qs, words tab qs a x.
  Proof.
    iIntros "(%Hpos & Ha & Hk & Hd)".
    iDestruct "Ha" as (u) "Ha". iDestruct "Hk" as (v) "Hk". iDestruct "Hd" as (w) "Hd".
    iExists (Shares u v w). by iFrame.
  Qed.

  Lemma exact_input (hold : O -> iProp Σ) a x :
    extended_input (at_pointer tab hold) a x.1 x.2 ⊣⊢
      ∃ qs, input qs (at_pointer tab hold) a x.
  Proof.
    rewrite (ExtendedLayout.layout tab hold a x). iSplit.
    - iIntros "[Hw Hx]". iDestruct (unpack with "Hw") as (qs) "Hw".
      iExists qs. rewrite layout. by iFrame.
    - iIntros "H". iDestruct "H" as (qs) "H".
      iEval (rewrite layout) in "H". iDestruct "H" as "[Hw $]". by iApply forget.
  Qed.
End Forget.
