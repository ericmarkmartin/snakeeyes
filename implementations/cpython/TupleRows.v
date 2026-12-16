From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime Increment CountWord SizeDispatch Payload TupleCollectCode
  ArrayCopyCounts TupleArrayFrame TupleArray TupleCollectModel TupleCommit TupleSupply TupleAlloc.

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
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id) (xs ys : list Id) (roots : gmultiset Id).

  Local Notation blank := (tuple_blank ptr outside reserve effects).
  Local Notation supply := (tuple_supply ptr outside reserve effects).
  Local Notation row := (tuple_row γ η ptr effects).

  Definition tuple_copied w ys v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ ∃ err, ⌜on_build_error effects AllocationFailed w err w⌝ ∗
         runtime w (Some err)) ∨
     (∃ x, ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x⌝ ∗ row x ys ∗ root γ x ∗
        runtime (copied effects w TuplePayload x ys) None))%I.

  (* Keep the source array loan separate across allocation. This
     preserves the pointer captured by PyList_AsTuple before the call. *)
  Definition source_array w src frac ys :=
    (pointer_array src frac (ptr <$> ys) ∗ (pointer_array src frac (ptr <$> ys) -∗ rows w))%I.

  (* A caller can loan just a segment of an inline array. Closing the
     loan before publication returns the rest of the row alongside the
     list rows that become part of the new runtime. *)
  Definition source_array_for (K : iProp Σ) w src frac ys :=
    (pointer_array src frac (ptr <$> ys) ∗
      (pointer_array src frac (ptr <$> ys) -∗ rows w ∗ K))%I.

  Lemma source_array_emp w src frac ys :
    source_array w src frac ys -∗ source_array_for emp w src frac ys.
  Proof.
    iIntros "[$ H]". iIntros "Hsrc". iSplitL; last done. by iApply "H".
  Qed.

  Lemma tuple_restore_to K (Φ : val -> iProp Σ) w roots a src frac ys p :
    residents_live resident w -> items_live w ys ->
    copy_retain (ta_newref a) -∗ blank a w (length ys) p -∗
    sequence_store γ η w roots -∗ counts (sequence_heap w) roots -∗
    upper_words ptr (sequence_heap w) -∗ source_array_for K w src frac ys -∗
    (∀ v, K -∗ tuple_copied w ys v -∗ Φ v) -∗
    tuple_fill a src frac (ptr <$> ys) p Φ.
  Proof.
    iIntros (Hr Hlive) "Hretain Hblank Hseq Hcounts Hupper [Hsrc Hrows] Hnext".
    iDestruct "Hblank" as (x [-> [Hfresh Houtside]])
      "(#Hbounds & Hlo & Hhi & Htype & Hsize & Hdst & Hsat & Htrack)".
    iEval (rewrite Nat2Z.id) in "Hdst".
    rewrite /tuple_fill length_fmap. iFrame "Hbounds Hdst Hsrc".
    iApply (copy_refs_run ptr outside _ _ _ _ _ Hlive with "Hretain Hcounts").
    iIntros "Hcounts Hsrc Hdst". iDestruct ("Hrows" with "Hsrc") as "[Hrows HK]".
    iApply wp_fupd. iApply (wp_wand with "Htrack"). iIntros (v) "Hreserve".
    iDestruct "Hreserve" as (pool) "Hreserve".
    iMod (tuple_commit token γ η ptr outside resident reserve effects w roots pool x ys
      Hr Hfresh Houtside Hlive
      with "Hseq Hcounts Hupper Hrows Hreserve Hlo Hhi Hsat [Htype Hsize Hdst]")
      as "(Hrow & Hroot & Hw)".
    { by iFrame "Hbounds Htype Hsize Hdst". }
    iModIntro. iApply ("Hnext" with "HK"). iRight. iExists x. by iFrame.
  Qed.

  Lemma tuple_restore w roots a src frac ys p :
    residents_live resident w -> items_live w ys ->
    copy_retain (ta_newref a) -∗ blank a w (length ys) p -∗
    sequence_store γ η w roots -∗ counts (sequence_heap w) roots -∗
    upper_words ptr (sequence_heap w) -∗ source_array w src frac ys -∗
    tuple_fill a src frac (ptr <$> ys) p (tuple_copied w ys).
  Proof.
    iIntros (Hr Hlive) "Hretain Hblank Hseq Hcounts Hupper Hsrc".
    iDestruct (source_array_emp with "Hsrc") as "Hsrc".
    iApply (tuple_restore_to emp _ _ _ _ _ _ _ _ Hr Hlive
      with "Hretain Hblank Hseq Hcounts Hupper Hsrc []").
    iIntros (v) "_ $".
  Qed.

  Definition tuple_copy_path e a w ys :=
    (fntbl_entry (ta_alloc a) (tuple_alloc_body e) ∗ copy_retain (ta_newref a) ∗
      supply e a w (length ys))%I.

  Lemma wp_tuple_copied_to K (Φ : val -> iProp Σ) e a api w roots pool src frac ys iv :
    val_to_Z iv i64 = Some (Z.of_nat (length ys)) -> ys ≠ [] ->
    residents_live resident w -> items_live w ys ->
    fntbl_entry api (array_body a) -∗ tuple_copy_path e a w ys -∗
    sequence_store γ η w roots -∗ counts (sequence_heap w) roots -∗
    upper_words ptr (sequence_heap w) -∗ source_array_for K w src frac ys -∗ reserve pool None -∗
    (∀ v, K -∗ tuple_copied w ys v -∗ Φ v) -∗
    WP call_index api src iv {{ Φ }}.
  Proof.
    iIntros (Hi Hys Hr Hlive) "Hapi (Halloc & Hretain & Hsupply) Hseq Hcounts Hupper Hsrc Hreserve Hnext".
    have Hi' : val_to_Z iv i64 = Some (Z.of_nat (length (ptr <$> ys))) by rewrite length_fmap.
    have Hpos : 0 < Z.of_nat (length ys) by destruct ys; [done|rewrite length_cons; lia].
    iApply (wp__PyTuple_FromArray a api src frac (ptr <$> ys) iv _ Hi' with "Hapi").
    rewrite decide_False; last by destruct ys.
    iPoseProof (wp_tuple_storage ptr outside reserve effects e a iv w _ pool Hi Hpos
      with "Halloc Hsupply Hreserve") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[-> Hfail]|Hnew]".
    - iDestruct "Hfail" as (pool' err Hfail) "Hreserve".
      iDestruct "Hsrc" as "[Harray Hrestore]". iDestruct ("Hrestore" with "Harray") as "[Hrows HK]".
      iLeft. iSplit; first done. iApply ("Hnext" with "HK").
      iLeft. iSplit; first done. iExists err. iSplit; first done.
      iExists roots, pool'. by iFrame.
    - iDestruct "Hnew" as (p ->) "Hblank". iRight. iExists p. iSplit; first done.
      by iApply (tuple_restore_to K Φ _ _ _ _ _ _ _ Hr Hlive
        with "Hretain Hblank Hseq Hcounts Hupper Hsrc Hnext").
  Qed.

  Theorem wp_tuple_copied e a api w roots pool src frac ys iv :
    val_to_Z iv i64 = Some (Z.of_nat (length ys)) -> ys ≠ [] ->
    residents_live resident w -> items_live w ys ->
    fntbl_entry api (array_body a) -∗ tuple_copy_path e a w ys -∗
    sequence_store γ η w roots -∗ counts (sequence_heap w) roots -∗
    upper_words ptr (sequence_heap w) -∗ source_array w src frac ys -∗ reserve pool None -∗
    WP call_index api src iv {{ tuple_copied w ys }}.
  Proof.
    iIntros (Hi Hys Hr Hlive) "Hapi Hpath Hseq Hcounts Hupper Hsrc Hreserve".
    iDestruct (source_array_emp with "Hsrc") as "Hsrc".
    iApply (wp_tuple_copied_to emp _ e a api w roots pool src frac ys iv Hi Hys Hr Hlive
      with "Hapi Hpath Hseq Hcounts Hupper Hsrc Hreserve []").
    iIntros (v) "_ $".
  Qed.
End Commit.
