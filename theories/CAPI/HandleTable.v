From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Loan Methods Publication Realization.
From SnakeEyes.CAPI Require Import Reference Binding BuildValue.

(* Opaque stable pointers. Only the receiver/publication interface
   uses these locations. Dereference, resizing and address reuse
   require additional memory and lifetime proofs. *)
Record table (O : Type) := Table {
  address : O -> loc;
  decode : loc -> O;
  nonnull : ∀ x, (address x).2 ≠ 0;
  inverse : ∀ x, decode (address x) = x
}.
Arguments Table {O} _ _ _ _.
Arguments address {O} _ _.
Arguments decode {O} _ _.
Arguments nonnull {O} _ _.
Arguments inverse {O} _ _.

Lemma distinct {O} (tab : table O) x y :
  address tab x = address tab y -> x = y.
Proof. intros H. by rewrite -(inverse tab x) H inverse. Qed.

Section Interface.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable tab : table O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition at_pointer (p : loc) x : iProp Σ :=
    (⌜p = address tab x⌝ ∗ hold x)%I.

  Lemma live_pointer x :
    live at_pointer (address tab x) x ⊣⊢ hold x.
  Proof.
    iSplit.
    - iIntros "(_ & _ & $)".
    - iIntros "$". iSplit; first by iPureIntro; apply nonnull. done.
  Qed.

  Definition read_pointer : binding Σ loc O.
  Proof.
    refine {| run := λ p Φ, Φ (decode tab p) |}.
    iIntros (p Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Definition outcome_pointer (out : result) :=
    match out with
    | Returned x => address tab x
    | Raised _ => NULL_loc
    end.

  Definition emit (out : result) := val_of_loc (outcome_pointer out).

  Lemma returned_pointer (out : result) after v :
    new_ref_result runtime at_pointer out after v ⊣⊢
      ⌜val_to_loc v = Some (outcome_pointer out)⌝ ∗
      success_refs hold out ∗ runtime after (pending out).
  Proof.
    destruct out as [x|e]; last by rewrite /success_refs left_id.
    iSplit.
    - iIntros "[H Hw]". iDestruct "H" as (p [Hp Hnz]) "[-> Hx]". by iFrame.
    - iIntros "(%Hp & Hx & Hw)". iFrame "Hw". iExists (address tab x).
      iSplit; first by iPureIntro; split; [done|apply nonnull]. by iFrame.
  Qed.

  Definition publish_pointer : binding Σ result val.
  Proof.
    refine {| run := λ out Φ, Φ (emit out) |}.
    iIntros (out Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Lemma read_spec :
    ⊢ loan_spec runtime (live at_pointer) hold read_pointer.
  Proof.
    iIntros "!>" (p x w) "[Hnz [-> Hx]] Hw".
    rewrite /read_pointer /= inverse. iFrame. iSplit; first done.
    iIntros "Hx". by iFrame.
  Qed.

  Lemma publish_spec :
    ⊢ publication_spec runtime hold pointer_value at_pointer publish_pointer.
  Proof.
    iIntros "!>" ([x|e] w) "Hx Hw"; iFrame "Hw".
    - iExists (address tab x). iSplit.
      + iPureIntro. split; [apply val_to_of_loc|apply nonnull].
      + by iFrame.
    - iPureIntro. apply val_to_of_loc.
  Qed.

  Lemma realize_read : realizable read_pointer.
  Proof. iIntros (p Φ) "H". by iExists (decode tab p). Qed.

  Lemma realize_publish : realizable publish_pointer.
  Proof. iIntros (out Φ) "H". by iExists (emit out). Qed.
End Interface.
