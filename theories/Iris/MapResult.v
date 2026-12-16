From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MapResult.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan ScalarLoan
  Realization RealizeEffects.

Section Map.
  Context {Σ : gFunctors} {W I A B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : I -> iProp Σ.
  Variable f : A -> B.
  Variable action : I -> effect W A E.
  Variable entry : binding Σ I (api_result A E).
  Definition map_entry := chain_binding entry (pure_binding f).

  Lemma realize_map : realizable entry -> realizable map_entry.
  Proof. intros H. apply realize_chain; first done. apply realize_pure. Qed.

  (* A projection can transfer an existing result resource. In
     particular, scalar projections need no ownership premise. *)
  Lemma implement_map (keep : A -> iProp Σ) (output : B -> iProp Σ) :
    (□ ∀ a, keep a -∗ output (f a)) -∗
    loan_operation runtime borrow keep action entry -∗
    loan_operation runtime borrow output (λ x, map_effect f (action x)) map_entry.
  Proof.
    iIntros "#Hmap #Hcall !>" (x w) "Hx Hw".
    iApply (run_chain runtime entry (pure_binding f) x (action x) (λ a, succeed (f a))
      w _ _ with "(Hcall Hx Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (a mid _) "[Hx Ha] Hw". iApply (run_succeed with "Hw").
      iFrame "Hx". by iApply "Hmap".
  Qed.

  Lemma map_scalar :
    loan_operation runtime borrow scalar action entry -∗
    loan_operation runtime borrow scalar (λ x, map_effect f (action x)) map_entry.
  Proof. iIntros "H". by iApply (implement_map scalar scalar with "[] H"). Qed.
End Map.
