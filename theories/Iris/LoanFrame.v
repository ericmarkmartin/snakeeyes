From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan LengthConversion.

(* A held key, handle or other linear resource can live beside the
   input or inside the runtime protocol. Both placements require the
   same resource back on both exits. No persistence is required. *)
Section Frame.
  Context {Σ : gFunctors} {W A B E : Type}.
  Variable extra : iProp Σ.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : B -> iProp Σ.

  Definition kept a := (extra ∗ input a)%I.
  Definition reserved w err := (extra ∗ runtime w err)%I.

  Variable step : A -> effect W B E.
  Variable f : binding Σ A (api_result B E).
  Local Notation operation r loan := (loan_operation r loan output step f).

  Lemma loan_frame : operation runtime kept ⊣⊢ operation reserved input.
  Proof.
    iSplit.
    - iIntros "#Hcall !>" (a w) "Ha [Hextra Hw]".
      iApply (run_wand f with "(Hcall [Hextra Ha] Hw)"); first by iFrame.
      iIntros (out) "H". iDestruct "H" as (t Hstep) "[[[Hextra Ha] Hr] Hw]".
      iExists t. by iFrame.
    - iIntros "#Hcall !>" (a w) "[Hextra Ha] Hw".
      iApply (run_wand f with "(Hcall Ha [Hextra Hw])"); first by iFrame.
      iIntros (out) "H". iDestruct "H" as (t Hstep) "[[Ha Hr] [Hextra Hw]]".
      iExists t. by iFrame.
  Qed.

  Lemma keep_loan : operation runtime input -∗ operation runtime kept.
  Proof.
    iIntros "#Hcall !>" (a w) "[Hextra Ha] Hw".
    iApply (run_effect_wand with "(Hcall Ha Hw)"). iIntros (out t _) "[Ha Hr]". by iFrame.
  Qed.

  Lemma reserve_loan : operation runtime input -∗ operation reserved input.
  Proof. rewrite -loan_frame. apply keep_loan. Qed.

  Lemma reserve_drop release drop :
    drop_value_spec runtime input release drop -∗
    drop_value_spec reserved input release drop.
  Proof.
    iIntros "#Hcall !>" (a err w) "Ha [Hextra Hw]".
    iApply (run_wand drop with "(Hcall Ha Hw)"). iIntros (_) "H".
    iDestruct "H" as (t Hd) "Hw". iExists t. by iFrame.
  Qed.
End Frame.
