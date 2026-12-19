From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract SequenceCalls Realization.

Section Sequence.
  Context {Σ : gFunctors} {Input A X B Y : Type}.
  Variable first : binding Σ A X.
  Variable second : binding Σ B Y.
  Variable start : Input -> A.
  Variable resume : Input -> X -> B.

  Lemma run_calls a Ψ Φ :
    run first (start a) Ψ -∗
    (∀ x, Ψ x -∗ run second (resume a x) Φ) -∗
    run (sequence_calls first second start resume) a Φ.
  Proof. iIntros "H Hk". by iApply (run_wand first with "H Hk"). Qed.

  Lemma realize_calls :
    realizable first -> realizable second ->
    realizable (sequence_calls first second start resume).
  Proof.
    iIntros (Hf Hs a Φ) "H".
    iMod (Hf (start a) _ with "H") as (x) "H". by iApply (Hs (resume a x)).
  Qed.
End Sequence.
