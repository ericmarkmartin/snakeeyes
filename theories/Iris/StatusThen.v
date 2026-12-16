From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Argument Effects Loan ScalarLoan
  Realization RealizeEffects.

(* Use the same loan twice in succession. This works with a single
   occurrence and never requires the underlying resource to persist. *)
Section Calls.
  Context {Σ : gFunctors} {W A B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable first : binding Σ A (api_result unit E).
  Variable next : binding Σ A (api_result B E).

  Definition entry := dependent_binding (λ a,chain_binding first
    (reindex_binding next (λ _ : unit,a))).

  Theorem implement check use :
    loan_operation runtime input scalar check first -∗
    loan_operation runtime input output use next -∗
    loan_operation runtime input output (λ a,chain (check a) (λ _,use a)) entry.
  Proof.
    iIntros "#Hcheck #Huse !>" (a w) "Ha Hw".
    iApply (run_chain runtime first (reindex_binding next (λ _ : unit,a))
      a (check a) (λ _,use a) w _ _ with "(Hcheck Ha Hw)").
    - by iIntros (e u _) "[$ _]".
    - iIntros ([] u _) "[Ha _] Hw". by iApply ("Huse" with "Ha Hw").
  Qed.

  Lemma realize : realizable first -> realizable next -> realizable entry.
  Proof.
    intros Hcheck Huse a Φ.
    exact (realize_chain _ _ Hcheck (realize_reindex _ (λ _ : unit,a) Huse) a Φ).
  Qed.
End Calls.
