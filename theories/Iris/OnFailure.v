From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnFailure.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Loan Realization.

Section Handle.
  Context {Σ : gFunctors} {W A B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable recover : A -> E -> W -> E -> W -> Prop.
  Variable handle : binding Σ (A * E) E.

  Definition handler_spec : iProp Σ :=
    (□ ∀ a old w,input a -∗ runtime w (Some old) -∗
      run handle (a,old) (λ e,∃ t,⌜recover a old w e t⌝ ∗ input a ∗ runtime t (Some e)))%I.

  Variable step : A -> effect W B E.
  Variable call : binding Σ A (api_result B E).

  Definition protected : binding Σ A (api_result B E).
  Proof.
    refine {| run := λ a Φ,run call a (λ out,match out with
      | Returned x => Φ (Returned x)
      | Raised old => run handle (a,old) (λ e,Φ (Raised e))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand call with "H").
    iIntros ([x|old]) "H"; first by iApply "Hk".
    iApply (run_wand handle with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Theorem implement_failure :
    loan_operation runtime input output step call -∗ handler_spec -∗
    loan_operation runtime input output (λ a,on_failure (step a) (recover a)) protected.
  Proof.
    iIntros "#Hcall #Hhandle !>" (a w) "Ha Hw".
    iApply (run_wand call with "(Hcall Ha Hw)").
    iIntros (out) "H". iDestruct "H" as (u Hstep) "[[Ha Hr] Hw]".
    destruct out as [v|old].
    - iExists u. iFrame. by iPureIntro; apply on_failure_returned.
    - iApply (run_wand handle with "(Hhandle Ha Hw)"). iIntros (e) "H".
      iDestruct "H" as (t Hreplace) "[Ha Hw]".
      iExists t. iFrame. iPureIntro. apply on_failure_raised. by exists old,u.
  Qed.

  Lemma realize_failure :
    realizable call -> realizable handle -> realizable protected.
  Proof.
    iIntros (Hcall Hhandle a Φ) "H".
    iMod (Hcall a _ with "H") as ([x|old]) "H"; first by iExists (Returned x).
    iMod (Hhandle (a,old) _ with "H") as (e) "H". by iExists (Raised e).
  Qed.
End Handle.

Section Scope.
  Context {Σ : gFunctors} {W A K E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable part : K -> iProp Σ.
  Variable key : A -> K.
  Variable recover : K -> E -> W -> E -> W -> Prop.
  Variable handle : binding Σ (K * E) E.

  (* Loan only the field needed by a handler, retaining all other
     occurrences until the operation finishes. *)
  Definition focus := reindex_binding handle (λ v : A * E,(key v.1,v.2)).
  Theorem loan_handler :
    (∀ a,input a -∗ part (key a) ∗ (part (key a) -∗ input a)) ->
    handler_spec runtime part recover handle -∗
    handler_spec runtime input (λ a,recover (key a)) focus.
  Proof.
    intros Hborrow. iIntros "#Hhandle !>" (a old w) "Ha Hw".
    iDestruct (Hborrow with "Ha") as "[Hk Hback]".
    iApply (run_wand handle with "(Hhandle Hk Hw)"). iIntros (e) "H".
    iDestruct "H" as (t Hfailure) "[Hk Hw]". iExists t. iFrame.
    iSplit; [done|by iApply "Hback"].
  Qed.
End Scope.
