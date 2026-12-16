From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan
  LengthConversion Realization RealizeEffects.

Section RetainDuring.
  Context {Σ : gFunctors} {W E A B C : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable keep : B -> iProp Σ.
  Variable live : C -> iProp Σ.
  Variable acquire : binding Σ A (api_result B E).
  Variable call : binding Σ A (api_result C E).
  Variable drop : binding Σ B unit.

  (* The worker operates on the original loan while an independent
     temporary protects the snapshot. Even an alias of the source
     needs a separate resource that can be consumed on both exits. *)
  Definition during_entry :=
    dependent_binding (λ a, chain_binding acquire
      (cleanup_binding (reindex_binding call (λ _ : B, a)) drop)).

  Lemma implement_during first action release :
    loan_operation runtime borrow keep first acquire -∗
    loan_operation runtime borrow live action call -∗
    drop_value_spec runtime keep release drop -∗
    loan_operation runtime borrow live
      (λ a, chain (first a) (λ tmp, cleanup release tmp (action a))) during_entry.
  Proof.
    iIntros "#Hfirst #Hcall #Hdrop !>" (a w) "Ha Hw".
    iApply (run_chain runtime acquire
      (cleanup_binding (reindex_binding call (λ _ : B, a)) drop)
      a (first a) (λ tmp, cleanup release tmp (action a)) w _ _ with "(Hfirst Ha Hw)").
    - by iIntros (e after _) "[$ _]".
    - iIntros (tmp ready _) "[Ha Htmp] Hw".
      iApply (run_cleanup runtime (reindex_binding call (λ _ : B, a)) drop tmp
        (action a) release ready (λ out _, borrow a ∗ success_refs live out)%I _
        with "(Hcall Ha Hw)").
      iIntros (out mid _) "HQ Hw". iApply (run_wand drop with "(Hdrop Htmp Hw)").
      iIntros (_) "H". iDestruct "H" as (after Hd) "Hw". iExists after. by iFrame.
  Qed.

  Lemma realize_during :
    realizable acquire -> realizable call -> realizable drop -> realizable during_entry.
  Proof.
    intros Ha Hc Hd a Φ.
    exact (realize_chain _ _ Ha (realize_cleanup _ _
      (realize_reindex call (λ _ : B, a) Hc) Hd) a Φ).
  Qed.
End RetainDuring.
