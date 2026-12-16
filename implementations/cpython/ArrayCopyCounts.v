From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReferenceCounts ReferenceCode ReferenceWrappers Retain ArrayCopy.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (ys : list Id) (roots : gmultiset Id).

  Definition copy_retain retain :=
    (∃ inc, fntbl_entry retain (impl__Py_NewRef inc) ∗
      fntbl_entry inc impl_Py_INCREF)%I.

  (* Each copied item uses _Py_NewRef. Even if the source contains the same
     object many times, the ordinary low-word increment saturates safely. *)
  Lemma copy_refs_run retain w roots ys R :
    items_live w ys -> copy_retain retain -∗ counts (sequence_heap w) roots -∗
    (counts (sequence_heap w) (roots ⊎ list_to_set_disj ys) -∗ R) -∗
    copy_refs retain (ptr <$> ys) R.
  Proof.
    revert roots. induction ys as [|y ys IH]; intros roots Hlive;
      iIntros "Hentries Hcounts Hnext".
    - rewrite list_to_set_disj_nil right_id. by iApply "Hnext".
    - iDestruct "Hentries" as (inc) "[#Hnew #Hinc]". rewrite fmap_cons /=.
      have Hy := Hlive y ltac:(apply elem_of_cons; by left).
      have Htail : items_live w ys.
      { intros z Hz. apply Hlive, elem_of_cons. by right. }
      iDestruct (expose_count _ _ _ _ _ Hy with "Hcounts") as (n Hpos) "[Hcount Hclose]".
      iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc _) with "Hnew").
      iApply (wp_retain with "Hinc"). iExists n. iFrame "Hcount". iSplit; first done.
      iIntros "Hcount". iModIntro. iSplit; first done.
      iEval (rewrite assoc) in "Hnext".
      iApply (IH _ Htail with "[] (Hclose Hcount) Hnext"). iExists inc. by iFrame "Hnew Hinc".
  Qed.

End Counts.
