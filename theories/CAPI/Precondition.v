From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Precondition.
From SnakeEyes.CAPI Require Import Reference ObjectCall.

Section Precondition.
  Context `{!refinedcG Σ}.
  Context {Arg W X O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : Arg -> X -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable call : Arg -> expr.

  Lemma object_when_equiv (allowed : X -> W -> Prop) (action : X -> effect W O E) :
    unary_when runtime receive allowed action (object_binding owned call) ⊣⊢
    (□ ∀ p x w, ⌜allowed x w⌝ -∗ receive p x -∗ runtime w None -∗
       WP call p {{ v,receive p x ∗ object_post runtime owned (action x w) v }})%I.
  Proof.
    iSplit; iIntros "#Hcall !>" (p x w Hvalid) "Hp Hw".
    - rewrite object_resources_equiv. by iApply ("Hcall" with "[//] Hp Hw").
    - iPoseProof ("Hcall" with "[//] Hp Hw") as "H".
      iEval (rewrite object_resources_equiv) in "H". iExact "H".
  Qed.
End Precondition.
