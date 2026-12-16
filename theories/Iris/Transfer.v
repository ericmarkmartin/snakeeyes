From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization.

Section Transfer.
  Context {Σ : gFunctors} {A B I : Type}.
  Variable input output : A -> I -> iProp Σ.
  Variable answer : A -> I -> B.

  (* The service reads a logical index, changes its private resources
     and returns an answer. The same index appears on both sides.
     It can include the entry world and the pending exception. *)
  Definition transfer : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ i, input a i ∗ (output a i -∗ Φ (answer a i)))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (i) "[Hi Ho]".
    iExists i. iFrame. iIntros "H". by iApply "Hk"; iApply "Ho".
  Defined.

  Lemma run_transfer a i Φ :
    input a i -∗ (output a i -∗ Φ (answer a i)) -∗ run transfer a Φ.
  Proof. iIntros "Hi Ho". iExists i. by iFrame. Qed.

  Theorem transfer_realizable :
    realizable transfer <-> (forall a i, input a i ==∗ output a i).
  Proof.
    split.
    - iIntros (Hrun a i) "Hi".
      iMod (Hrun a (λ _, output a i) with "[Hi]") as (_) "H"; last done.
      iApply (run_transfer a i with "Hi"). by iIntros "$".
    - iIntros (Hupdate a Φ) "H". iDestruct "H" as (i) "[Hi Ho]".
      iMod (Hupdate a i with "Hi") as "H". iModIntro. iExists (answer a i). by iApply "Ho".
  Qed.
End Transfer.
