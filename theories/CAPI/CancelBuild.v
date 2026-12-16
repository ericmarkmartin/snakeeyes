From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Result Construction CancelBuild.
From SnakeEyes.Iris Require Import Contract CancelBuild.
From SnakeEyes.CAPI Require Import Unary Status Binding Ssize Construction CheckedPointer.

Section Cancel.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : construction_model W O E.
  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.

  Definition discard_vacant_spec kind (drop : loc) :=
    discard_vacant reclaim runtime building kind (projected_binding (call_ptr drop) (λ _, tt)).

  Definition cancel_result kind n w := status_post runtime (cancel_build model reclaim kind n w).

  Lemma wp_cancel_build kind make drop iv n w :
    val_to_Z iv ssize_t = Some n ->
    create_spec model runtime building kind make -∗
    discard_vacant_spec kind drop -∗ runtime w None -∗
    WP Call (Val make) [Val iv] {{ on_pointer (cancel_result kind n w (i2v (-1) i32))
      (λ p, WP call_ptr drop p {{ _, cancel_result kind n w (i2v 0 i32) }}) }}.
  Proof.
    iIntros (Hv) "Hmake Hdrop Hw". iEval (rewrite create_spec_equiv) in "Hmake".
    iPoseProof (run_cancel_build model reclaim runtime index_value pointer_value wp_if_precond
      building kind (create_entry make) (projected_binding (call_ptr drop) (λ _, tt)) iv n w Hv
      with "Hmake Hdrop Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[[Hv H]|H]".
    - iLeft. iFrame "Hv". iDestruct "H" as (e after Hresult) "Hw".
      iExists (Raised e), after. by iFrame.
    - iRight. iDestruct "H" as (p) "(Hv & Htest & Hcall)".
      iExists p. iFrame "Hv Htest". iApply (wp_wand with "Hcall").
      iIntros (u) "(%after & %Hresult & Hw)". iExists (Returned tt), after. by iFrame.
  Qed.
End Cancel.
