From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError HookFrame.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Loan ResultLoan SuccessLoan
  LengthConversion OnError Realization RealizeEffects.

Section Pair.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable which : route.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable first : binding Σ A (api_result O E).
  Variable lookup : binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.

  Definition gather := dependent_binding (λ x,
    chain_binding (on_error_binding lookup drop) (pure_binding (arrange which x))).
  Definition entry := chain_binding first gather.

  Theorem implement_pair release initial read :
    loan_operation runtime input hold initial first -∗
    loan_operation runtime hold hold read lookup -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime input (together hold hold)
      (λ a,acquire which release (initial a) read) entry.
  Proof.
    iIntros "#Hfirst #Hread #Hdrop !>" (a w) "Ha Hw".
    iPoseProof (guard_loan runtime hold release drop hold read lookup
      with "Hread Hdrop") as "#Hguard".
    iApply (run_chain runtime first gather a (initial a)
      (λ x,chain (on_error release x (read x)) (λ y,succeed (arrange which x y)))
      w _ _ with "(Hfirst Ha Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (x mid _) "[Ha Hx] Hw". iApply (run_effect_frame with "Ha").
      iApply (run_chain runtime (on_error_binding lookup drop)
        (pure_binding (arrange which x)) x (on_error release x (read x))
        (λ y,succeed (arrange which x y)) mid _ _ with "(Hguard Hx Hw)").
      + by iIntros (e last _) "_".
      + iIntros (y last _) "[Hx Hy] Hw".
        iApply (run_succeed runtime (arrange which x) y last with "Hw").
        destruct which; by iFrame.
  Qed.

  Lemma realize_pair :
    realizable first -> realizable lookup -> realizable drop -> realizable entry.
  Proof.
    intros Hf Hread Hd. apply realize_chain; first done.
    intros x Φ. exact (realize_chain _ _ (realize_on_error _ _ Hread Hd)
      (realize_pure (arrange which x)) x Φ).
  Qed.
End Pair.
