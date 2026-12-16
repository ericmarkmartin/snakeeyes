From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization.

(* An atomic logical service with an input-dependent resource and
   output. The state index can carry private data such as the previous
   value of a destination cell. Realization requires an actual update. *)
Section Service.
  Context {Σ : gFunctors} {A X B : Type}.
  Variable input : A -> X -> iProp Σ.
  Variable answer : A -> X -> B.
  Variable output : A -> X -> iProp Σ.

  Definition step : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ x, input a x ∗ (output a x -∗ Φ (answer a x)))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (x) "[Hin H]".
    iExists x. iFrame. iIntros "Hout". iApply "Hk". by iApply "H".
  Defined.

  Lemma run_step a x Φ :
    input a x -∗ (output a x -∗ Φ (answer a x)) -∗ run step a Φ.
  Proof. iIntros "Hin Hk". iExists x. by iFrame. Qed.

  Lemma realize_step :
    (∀ a x, input a x ==∗ output a x) -> realizable step.
  Proof.
    iIntros (Hupdate a Φ) "H". iDestruct "H" as (x) "[Hin H]".
    iMod (Hupdate a x with "Hin") as "Hout". iModIntro.
    iExists (answer a x). by iApply "H".
  Qed.
End Service.
