From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListCounts ListRoots ListRepeatCounts ListExtendFrame ListExtendLoop ArrayCopyCounts.

Local Open Scope Z_scope.

Section Commit.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Definition extension_retain e := @copy_retain Σ _ (xe_new e).

  Lemma extension_refs_run e w roots ys R :
    items_live w ys -> extension_retain e -∗ counts (sequence_heap w) roots -∗
    (counts (sequence_heap w) (roots ⊎ list_to_set_disj ys) -∗ R) -∗
    extend_refs e (ptr <$> ys) R.
  Proof. exact (copy_refs_run ptr outside (xe_new e) w roots ys R). Qed.

  (* The copy loop has installed the new slots. Transfer precisely its
     extra physical counts into edges, keeping the caller's roots fixed.
     The source may be a tuple, and may contain the receiver itself. *)
  Lemma extension_commit w roots pool x header xs ys :
    residents_live resident w -> items_live w ys ->
    let after := put_payload w x header (Published ListPayload (xs ++ ys)) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload xs -∗
    counts (sequence_heap w) (roots ⊎ list_to_set_disj ys) -∗
    upper_words ptr (sequence_heap w) -∗ other_lists token γ η ptr w x -∗
    stored_list token ptr x header (xs ++ ys) -∗ reserve pool None ==∗
    runtime after None.
  Proof.
    iIntros (Hresident Hys after) "Hseq Hpub Hcounts Hupper Hrest Hentry Hpool".
    iAssert (⌜object_at (sequence_heap w) x (list_record header xs)⌝)%I as %Hx.
    { iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
      iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct (transfer_extend ptr outside _ _ _ _ _ _ Hx with "Hcounts Hupper")
      as "[Hcounts Hupper]".
    iDestruct (published_live with "Hseq Hpub") as %Hxs.
    have Hlive : items_live w (xs ++ ys).
    { intros z Hz. apply elem_of_app in Hz as [Hz|Hz]; [by apply Hxs|by apply Hys]. }
    iMod (SequenceStorage.update_payload _ _ _ _ _ _ _ _ (ModifyList xs (xs ++ ys))
      (proj2 (full_slots_live _ _) Hlive) with "Hseq Hpub") as "[Hseq Hpub]".
    iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
    iModIntro. iExists roots, pool. iSplit; first by iPureIntro; apply residents_put.
    by iFrame.
  Qed.
End Commit.
