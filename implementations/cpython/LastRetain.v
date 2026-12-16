From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment ReferenceCode ReferenceWrappers Retain ReferenceCounts ReleaseCounts
  Immortal CountWord Decrement Release ReservePool ListRuntime DropContinuation LastReference.

Local Open Scope Z_scope.

Section Retain.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable rows : sequence_world Id -> iProp Σ.
  Local Notation last := (last_reference γ η ptr outside resident reserve rows).
  Implicit Types (w : sequence_world Id) (x y : Id).

  (* The last-reference invariant is local to x. Promoting another
     live object may increase or saturate its count without disturbing x. *)
  Lemma last_retain x y w err :
    x ≠ y -> live (sequence_heap w) y ->
    last x w err -∗ can_retain (ptr y) (root γ y ∗ last x w err).
  Proof.
    iIntros (Hne Hy) "Hw".
    iDestruct "Hw" as (roots pool Hfree Hzero Hr)
      "(Hseq & [Hcells Hhigh] & Hrows & Hreserve & Hone & Hhi)".
    have Hy' : live (delete x (sequence_heap w)) y.
    { destruct Hy as [d Hd]. exists d. by rewrite /object_at lookup_delete_ne. }
    iDestruct (expose_count_in _ _ _ _ _ _ Hy' with "Hcells") as (n Hpos) "[Hword Hclose]".
    iExists n. iFrame "Hword". iSplit; first done. iIntros "Hword".
    iMod (root_from_sequence _ _ _ _ _ Hy with "Hseq") as "[Hseq Hroot]".
    iModIntro. iFrame "Hroot".
    have Heq : roots ⊎ {[+ x +]} ⊎ {[+ y +]} = roots ⊎ {[+ y +]} ⊎ {[+ x +]}
      by multiset_solver.
    iEval (rewrite Heq) in "Hseq".
    iExists (roots ⊎ {[+ y +]}), pool.
    iSplit. { iPureIntro. multiset_solver. }
    iFrame "Hseq Hrows Hreserve Hone Hhi Hhigh".
    iSplit; first done. iSplit; first done. by iApply "Hclose".
  Qed.

  Theorem wp_newref_last api helper inc x y w err :
    x ≠ y -> live (sequence_heap w) y ->
    fntbl_entry api (impl_Py_NewRef helper) -∗ fntbl_entry helper (impl__Py_NewRef inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ last x w err -∗
    WP call_ptr api (ptr y) {{ v, ⌜v = val_of_loc (ptr y)⌝ ∗ root γ y ∗ last x w err }}.
  Proof.
    iIntros (Hne Hy) "Hfn Hhelper Hinc Hw".
    iApply (wp_reference_export _ _ _ _ _ (val_to_of_loc _) with "Hfn").
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc _) with "Hhelper").
    iApply (wp_retain with "Hinc").
    iPoseProof (last_retain _ _ _ _ Hne Hy with "Hw") as "H".
    iApply (can_retain_mono with "H"). by iIntros "$".
  Qed.
End Retain.
