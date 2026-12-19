From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Loan Publication OperatorPhase Ownership Realization.
From SnakeEyes.CAPI Require Import Reference Binding HandleTable HandleDrop.

(* These are logical table lookups at a foreign entry. Testing a C
   pointer inside an actual body needs separate memory evidence. *)
Section Decode.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable tab : table O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation receiver := (at_pointer tab hold).

  Lemma resolve : ⊢ loan_spec runtime receiver hold (read_pointer tab).
  Proof.
    iIntros "!>" (p x w) "[-> Hx] Hw".
    rewrite /read_pointer /= inverse. iFrame. iSplit; first done. by iIntros "$".
  Qed.

  Definition optional : binding Σ loc (option O).
  Proof.
    refine {| run := λ p Φ,
      Φ (if decide (p = NULL_loc) then None else Some (decode tab p)) |}.
    iIntros (p Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Lemma nullable : ⊢ loan_spec runtime (live_argument receiver) (accepted_ref hold) optional.
  Proof.
    iIntros "!>" (p [x|] w) "Hp Hw".
    - iDestruct "Hp" as "[%Hnz [-> Hx]]".
      rewrite /optional /= decide_False; last by intros Heq; rewrite Heq in Hnz.
      rewrite inverse. iFrame. iSplit; first done. by iIntros "$".
    - iDestruct "Hp" as %->. rewrite /optional /= decide_True; last done. by iFrame.
  Qed.

  Lemma realize : realizable optional.
  Proof. iIntros (p Φ) "H". rewrite /optional /=. by iExists _. Qed.
End Decode.

Section Testable.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id} {W E : Type}.
  Variable tab : table Id.
  Variable γ : object_names.
  Variable runtime : W -> option E -> iProp Σ.
  Local Notation owned := (at_pointer tab (testable γ tab)).

  (* This assumption is needed only for successful publications at
     live objects. The caller receives the original graph occurrence. *)
  Definition checkable :=
    (□ ∀ w x,root γ x -∗ runtime w None -∗
      wp_if_precond (address tab x) ∗ root γ x ∗ runtime w None)%I.

  Theorem publish : checkable -∗
    publication_spec runtime (root γ) pointer_value owned (publish_pointer tab).
  Proof.
    iIntros "#H !>" ([x|e] w) "Hx Hw".
    - iDestruct ("H" with "Hx Hw") as "(Hptr & Hx & Hw)".
      iFrame "Hw". iExists (address tab x). iSplit.
      + iPureIntro. split; [apply val_to_of_loc|apply nonnull].
      + by iFrame.
    - iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.
End Testable.
