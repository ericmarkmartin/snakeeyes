From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization.

(* A projection of a store with a private resource index. The client
   recovers exactly the authority opened for this read. *)
Section Project.
  Context {Σ : gFunctors} {W I A B : Type}.
  Variable store : W -> I -> iProp Σ.
  Variable project : W -> A -> option B.

  Definition storage_read : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ w i b, store w i ∗ ⌜project w a = Some b⌝ ∗
      (store w i -∗ Φ b))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w i b) "(Hs & %Hb & H)".
    iExists w, i, b. iFrame. iSplit; first done.
    iIntros "Hs". by iApply "Hk"; iApply "H".
  Defined.

  Lemma realize_storage_read : realizable storage_read.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w i b) "(Hs & _ & Hk)".
    iModIntro. iExists b. by iApply "Hk".
  Qed.

  Lemma run_storage_read w i a b (Φ : B -> iProp Σ) :
    project w a = Some b -> store w i -∗ (store w i -∗ Φ b) -∗ run storage_read a Φ.
  Proof. iIntros (Hb) "Hs Hk". iExists w, i, b. by iFrame. Qed.
End Project.
