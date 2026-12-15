From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract OptionalObject.
From SnakeEyes.CAPI Require Import Binding Reference Exception.

Section OptionalObject.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable exception_type : W -> E -> loc.

  Definition pointer_test v (nonnull : bool) : iProp Σ :=
    (∃ p, ⌜val_to_loc v = Some p ∧ (if nonnull then p.2 <> 0 else p = NULL_loc)⌝ ∗
      wp_if_precond p)%I.

  Lemma pointer_choice v (yes no : iProp Σ) :
    (pointer_test v true ∗ yes) ∨ (pointer_test v false ∗ no) -∗
    ∃ p, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ((⌜p.2 <> 0⌝ ∗ yes) ∨ (⌜p = NULL_loc⌝ ∗ no)).
  Proof.
    iIntros "[[H Hy]|[H Hn]]"; iDestruct "H" as (p [Hv Hp]) "Ht";
      iExists p; iFrame "Ht"; iSplit; first done.
    - iLeft. by iFrame.
    - done.
    - iRight. by iFrame.
  Qed.

  Definition test_objects : iProp Σ :=
    (□ ∀ p obj, owned p obj -∗ wp_if_precond p ∗ owned p obj)%I.

  Definition test_indicator : iProp Σ :=
    (□ ∀ w e, runtime w (Some e) -∗
      wp_if_precond (exception_type w e) ∗ runtime w (Some e))%I.

  Lemma test_strong :
    test_objects -∗ test_spec pointer_value owned pointer_test.
  Proof.
    iIntros "#Htest !>" ([x|] v) "Href".
    - iDestruct "Href" as (p [Hv Hnz]) "Hp".
      iDestruct ("Htest" with "Hp") as "[Ht Hp]". iSplitL "Ht".
      + iExists p. by iFrame.
      + iExists p. by iFrame.
    - iDestruct "Href" as %Hv. iSplit; last done.
      iExists NULL_loc. iSplit; first done. iApply wp_if_precond_null.
  Qed.

  Definition indicator_entry (api : loc) := projected_binding (λ _ : unit, Call (Val api) []) id.

  Lemma test_occurred api :
    occurred_spec runtime exception_type api -∗ test_indicator -∗
    indicator_spec runtime pointer_test (indicator_entry api).
  Proof.
    iIntros "#Hapi #Htest !>" (w err) "Hw".
    iPoseProof ("Hapi" with "Hw") as "H". iApply (wp_wand with "H"). iIntros (v) "[%Hv Hw]".
    destruct err as [e|].
    - iDestruct ("Htest" with "Hw") as "[Ht $]". iExists (exception_type w e). by iFrame.
    - iFrame "Hw". iExists NULL_loc. iSplit; first done. iApply wp_if_precond_null.
  Qed.

  Definition promotion_entry (api : loc) := projected_binding (λ v, Call (Val api) [Val v]) id.

  Lemma promote_borrow api :
    xnewref_spec runtime owned live address api -∗
    promote_spec runtime pointer_value owned live address (promotion_entry api).
  Proof.
    iIntros "#Hapi !>" (v obj w err Hv) "Hw".
    iPoseProof ("Hapi" $! v obj w err with "[] Hw") as "H".
    { iPureIntro. by apply borrowed_equiv. }
    iApply (wp_wand with "H"). iIntros (r) "[_ H]". rewrite optional_ref_equiv. done.
  Qed.
End OptionalObject.
