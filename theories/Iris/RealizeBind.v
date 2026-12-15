From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Bind Realization.

Section Bind.
  Context {Σ : gFunctors} {I A B : Type}.

  Lemma realize_finish (x : A) : realizable (finish (Σ:=Σ) x).
  Proof. iIntros ([] Φ) "H". by iExists x. Qed.

  Lemma realize_invoke (entry : binding Σ I A) (arg : I) (next : A -> program Σ B) :
    realizable entry -> (∀ x, realizable (next x)) -> realizable (invoke entry arg next).
  Proof.
    iIntros (Hentry Hnext [] Φ) "H".
    iMod (Hentry arg _ with "H") as (a) "H". by iApply (Hnext a tt).
  Qed.

  Lemma realize_dispatch (body : I -> program Σ A) :
    (∀ x, realizable (body x)) -> realizable (dispatch body).
  Proof. intros H x Φ. exact (H x tt Φ). Qed.
End Bind.
