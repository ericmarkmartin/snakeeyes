From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Argument Loan.

Section Projection.
  Context {Σ : gFunctors} {W A B C E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable part : B -> iProp Σ.
  Variable output : C -> iProp Σ.
  Variable select : A -> B.
  Variable action : B -> effect W C E.
  Variable entry : binding Σ B (api_result C E).

  Lemma loan_project :
    (∀ a,input a -∗ part (select a) ∗ (part (select a) -∗ input a)) ->
    loan_operation runtime part output action entry -∗
    loan_operation runtime input output (λ a,action (select a)) (reindex_binding entry select).
  Proof.
    intros Hpart. iIntros "#Hentry !>" (a w) "Ha Hw".
    iDestruct (Hpart with "Ha") as "[Hb Hback]".
    iApply (run_wand entry with "(Hentry Hb Hw)"). iIntros (out) "H".
    iDestruct "H" as (u Hstep) "[[Hb Hr] Hw]". iExists u.
    iSplit; first done. iFrame. by iApply "Hback".
  Qed.
End Projection.
