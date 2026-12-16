From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects StatusFilter ExceptionFilter.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Loan ScalarLoan
  ExceptionFilter Realization RealizeEffects RealizeFilter.

Section Filter.
  Context {Σ : gFunctors} {W A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable matches : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable step : A -> effect W unit E.
  Variable call : binding Σ A (api_result unit E).
  Variable test : binding Σ E bool.
  Variable release : binding Σ E unit.

  Definition entry := chain_binding (catch_binding call test release) (pure_binding (λ _,tt)).

  Theorem implement :
    loan_operation runtime input scalar step call -∗
    exception_test_spec runtime matches test -∗
    exception_clear_spec runtime matches clear release -∗
    loan_operation runtime input scalar (λ a,silence matches clear (step a)) entry.
  Proof.
    iIntros "#Hcall #Htest #Hclear !>" (a w) "Ha Hw".
    iPoseProof (run_catch runtime matches clear scalar call test release a w (step a)
      (input a) with "Htest Hclear (Hcall Ha Hw)") as "H".
    iApply (run_chain runtime (catch_binding call test release) (pure_binding (λ _,tt))
      a (catch_missing matches clear (step a)) (λ _,succeed tt) w _ _ with "H").
    - by iIntros (e t _) "[$ _]".
    - iIntros (out u _) "[Ha _] Hw". iApply (run_succeed with "Hw"). by iFrame.
  Qed.

  Lemma realize :
    realizable call -> realizable test -> realizable release -> realizable entry.
  Proof. intros. apply realize_chain; [by apply realize_catch|apply realize_pure]. Qed.
End Filter.
