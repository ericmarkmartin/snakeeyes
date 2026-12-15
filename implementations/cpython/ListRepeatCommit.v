From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListRepeatSlot ListRepeatModel ListRepeatReturn ListCounts ListRoots
  BulkCounts ListRepeatCounts.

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
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable empty : Id.
  Variable other : sequence_ops (sequence_world Id) Id loc.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation ops := (product_ops effects (max_int i64) empty other).
  Local Notation output := (sequence_result runtime receiver owned).

  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x : Id) (header : sequence_header Id)
    (items : list Id) (roots : gmultiset Id).

  (* Convert the completed increments to graph edges in one update.
     Keep the API's return root separate until the actual _Py_NewRef. *)
  Lemma repeat_commit w roots pool x header items n :
    1 < n -> residents_live resident w ->
    let after := put_payload w x header (Published ListPayload (repeat_items n items)) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items -∗
    counts (sequence_heap w) (roots ⊎ bulk_edges items (Z.to_nat (n-1))) -∗
    upper_words ptr (sequence_heap w) -∗ other_lists token γ η ptr w x -∗
    stored_list token ptr x header (repeat_items n items) -∗ reserve pool None ==∗
    runtime after None.
  Proof.
    iIntros (Hn Hresident after) "Hseq Hpub Hcounts Hupper Hrest Hentry Hpool".
    iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
    { iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
      iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct (transfer_repeat ptr outside _ _ _ _ _ _ Hn Hx with "Hcounts Hupper")
      as "[Hcounts Hupper]".
    iMod (repeat_inplace effects γ η w roots x header items n ltac:(lia) with "Hseq Hpub")
      as "(Hseq & Hpub & Hroot & _)".
    iMod (release_sequence_root with "Hseq Hroot") as "Hseq".
    have Hsame : (roots ⊎ {[+ x +]}) ∖ {[+ x +]} = roots.
    { apply gmultiset_eq. intros z. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    iEval (rewrite Hsame) in "Hseq".
    iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
    iModIntro. iExists roots, pool. iSplit; first by iPureIntro; apply residents_put.
    by iFrame.
  Qed.

  Lemma repeat_finish l w roots pool x header items n :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    1 < n -> Z.of_nat (length items)*n ≤ max_int i64 -> residents_live resident w ->
    repeat_retain l -∗ receiver (ptr x) x -∗
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items -∗
    counts (sequence_heap w) (roots ⊎ bulk_edges items (Z.to_nat (n-1))) -∗
    upper_words ptr (sequence_heap w) -∗ other_lists token γ η ptr w x -∗
    stored_list token ptr x header (repeat_items n items) -∗ reserve pool None -∗
    repeat_success l (ptr x) (output (ptr x) x (combine_sequence ops InPlace x (RepeatBy n) w)).
  Proof.
    iIntros (Hrow Hclass Hn Hfit Hresident)
      "Hnew Hp Hseq Hpub Hcounts Hupper Hrest Hentry Hpool".
    iMod (repeat_commit w roots pool x header items n Hn Hresident
      with "Hseq Hpub Hcounts Hupper Hrest Hentry Hpool") as "Hw".
    iApply (wp_repeat_return with "Hnew Hp Hw").
    by apply (repeat_extended _ _ _ _ w x header items n Hrow Hclass Hn Hfit).
  Qed.
End Commit.
