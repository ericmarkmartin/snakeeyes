From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception RetryOnce.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Indicator Realization.

Section Retry.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable attempt : A -> effect W O E.
  Variable dismiss : E -> W -> W -> Prop.
  Variable call : binding Σ A (api_result O E).
  Variable clear : binding Σ unit unit.

  (* A successful first attempt transfers its reference immediately.
     A failed one returns the input loan. The actor clearing its error
     may itself run callbacks before the second use of the loan. *)
  Definition retry_call : binding Σ A (api_result O E).
  Proof.
    refine {| run := λ a Φ, run call a (λ out, match out with
    | Returned y => Φ (Returned y)
    | Raised _ => run clear tt (λ _, run call a Φ)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([y|e]) "H"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_retry :
    realizable call -> realizable clear -> realizable retry_call.
  Proof.
    iIntros (Hcall Hclear a Φ) "H". iMod (Hcall a _ with "H") as ([y|e]) "H".
    - by iExists (Returned y).
    - iMod (Hclear tt _ with "H") as (_) "H". by iApply Hcall.
  Qed.

  Lemma implement_retry :
    loan_operation runtime input hold attempt call -∗ clear_spec runtime dismiss clear -∗
    loan_operation runtime input hold (λ a, retry_once (attempt a) dismiss) retry_call.
  Proof.
    iIntros "#Hcall #Hclear !>" (a w) "Ha Hw".
    iApply (run_wand call with "(Hcall Ha Hw)"). iIntros ([y|e]) "H".
    - iDestruct "H" as (after Hfirst) "[Hrefs Hw]".
      iExists after. iFrame. iPureIntro. left. by exists y.
    - iDestruct "H" as (mid Hfirst) "[[Ha _] Hw]".
      iApply (run_wand clear with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (fresh Hrelease) "Hw".
      iApply (run_wand call with "(Hcall Ha Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hsecond) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. right. exists fresh. split; last done. by exists e,mid.
  Qed.
End Retry.
