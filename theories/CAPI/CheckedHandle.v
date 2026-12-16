From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loan Realization.
From SnakeEyes.CAPI Require Import Reference BuildValue HandleTable.

Section Checked.
  Context {Σ : gFunctors} {Id W E : Type}.
  Variable tab : table Id.

  (* The decoder is total as a mathematical function. Only pointers in
     its table may reach a non-null object worker. This validity check
     is a precondition, so no C test or physical lookup is implied. *)
  Definition checked_read : binding Σ loc Id.
  Proof.
    refine {| run := λ p Φ, (⌜p = address tab (decode tab p)⌝ ∗ Φ (decode tab p))%I |}.
    iIntros (p Φ Ψ) "[$ H] Hk". by iApply "Hk".
  Defined.

  Lemma checked_nonnull p Φ :
    run checked_read p Φ -∗ ⌜p.2 ≠ 0⌝ ∗ run (read_pointer tab) p Φ.
  Proof.
    iIntros "[%Hp $]". iPureIntro. rewrite Hp. apply nonnull.
  Qed.

  Lemma realize_checked : realizable checked_read.
  Proof. iIntros (p Φ) "[_ H]". by iExists (decode tab p). Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  Lemma checked_spec :
    ⊢ loan_spec runtime (live (at_pointer tab hold)) hold checked_read.
  Proof.
    iIntros "!>" (p x w) "[Hnz [-> Hx]] Hw".
    rewrite /checked_read /= inverse. iFrame. iSplit; first done. iSplit; first done.
    iIntros "Hx". by iFrame.
  Qed.
End Checked.
