From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ExceptionFilter QuietEffect.
From SnakeEyes.Iris Require Import Contract Bind Effects Methods Loan OperatorPhase
  Indicator Quiet Realization RealizeEffects.

Section Optional.
  Context {Σ : gFunctors} {W E A B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : B -> iProp Σ.
  Variable action : A -> effect W B E.
  Variable call : binding Σ A (api_result B E).
  Local Notation output := (accepted_ref hold).

  (* This adapter preserves errors. Suppression below is a separate
     operation, reserved for calls which explicitly clear on failure. *)
  Definition present := chain_binding call (pure_binding Some).

  Lemma present_ok :
    loan_operation runtime input hold action call -∗
    loan_operation runtime input output (λ a,optional_result (action a)) present.
  Proof.
    iIntros "#Hcall !>" (a w) "Ha Hw".
    iApply (run_chain runtime call (pure_binding Some) a (action a)
      (λ x,succeed (Some x)) w _ _ with "(Hcall Ha Hw)").
    - by iIntros (e u _) "$".
    - iIntros (x u _) "HQ Hw". by iApply (run_succeed with "Hw HQ").
  Qed.

  Lemma realize_present : realizable call -> realizable present.
  Proof. intros Hcall. apply realize_chain; [done|apply realize_pure]. Qed.

  Variable clear : E -> W -> W -> Prop.
  Variable reset : binding Σ unit unit.

  Definition entry := dispatch (λ a,invoke (suppress reset call) a
    (λ x,finish (@Returned (option B) E x))).

  Theorem implement :
    loan_operation runtime input hold action call -∗ clear_spec runtime clear reset -∗
    loan_operation runtime input output (λ a,QuietEffect.suppress clear (action a)) entry.
  Proof.
    iIntros "#Hcall #Hclear !>" (a w) "Ha Hw".
    iPoseProof (run_quiet runtime clear reset call a (action a) w
      (λ seen,input a ∗ output seen)%I with "Hclear [Ha Hw]") as "H".
    { iApply (run_effect_wand with "(Hcall Ha Hw)"). by iIntros ([x|e] t _) "$". }
    iApply (run_wand (suppress reset call) with "H"). iIntros (seen) "H".
    iDestruct "H" as (t Hquiet) "[HQ Hw]". iExists t. iFrame.
    iPureIntro. apply quiet_iff. by exists seen.
  Qed.

  Lemma realize : realizable call -> realizable reset -> realizable entry.
  Proof.
    iIntros (Hcall Hreset a Φ) "H".
    iMod (Hcall a _ with "H") as ([x|e]) "H".
    - by iExists (Returned (Some x)).
    - iMod (Hreset tt _ with "H") as ([]) "H". by iExists (Returned None).
  Qed.
End Optional.
