From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime Increment TupleCollectCode TupleArrayFrame TupleArray TupleCollectModel
  TupleRows ReserveFields ListRetain ListSetRelease ConstantCounts.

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

  Variable empty : Id.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation converted := (tuple_copied token γ η ptr outside resident reserve effects).
  Local Notation loan := (source_array token γ η ptr).

  Definition tuple_result w ys v :=
    if decide (ys = []) then
      (⌜v = val_of_loc (ptr empty) ∧ exact_empty effects empty w⌝ ∗
       low_count (ptr empty) (max_int u32) ∗ root γ empty ∗ runtime w None)%I
    else converted w ys v.

  Definition tuple_path e a rt w ys :=
    if decide (ys = []) then
      (⌜exact_empty effects empty w ∧ ptr empty = empty_tuple rt⌝ ∗
        fntbl_entry (ta_empty a) (impl_tuple_get_empty rt) ∗
        loc_in_bounds rt (ly_size struct_runtime) ∗ low_count (ptr empty) (max_int u32))%I
    else tuple_copy_path ptr outside reserve effects e a w ys.

  Lemma wp_tuple_result_to K (Φ : val -> iProp Σ) e a api rt w roots pool src frac ys iv :
    val_to_Z iv i64 = Some (Z.of_nat (length ys)) ->
    residents_live resident w -> items_live w ys ->
    fntbl_entry api (array_body a) -∗ tuple_path e a rt w ys -∗
    sequence_store γ η w roots -∗ counts (sequence_heap w) roots -∗
    upper_words ptr (sequence_heap w) -∗ source_array_for token γ η ptr K w src frac ys -∗
    reserve pool None -∗ (∀ v, K -∗ tuple_result w ys v -∗ Φ v) -∗
    WP call_index api src iv {{ Φ }}.
  Proof.
    iIntros (Hi Hr Hlive) "Hfn Hpath Hseq Hcounts Hupper Harray Hreserve Hnext".
    iEval (rewrite /tuple_result) in "Hnext". rewrite /tuple_path. destruct (decide (ys = [])) as [->|Hys]; last first.
    { by iApply (wp_tuple_copied_to token γ η ptr outside resident reserve effects K Φ
        e a api w roots pool src frac ys iv Hi Hys Hr Hlive
        with "Hfn Hpath Hseq Hcounts Hupper Harray Hreserve Hnext"). }
    iDestruct "Hpath" as "(%Hempty & Hempty & Hrt & Hsat)".
    destruct Hempty as [Hexact Heq].
    iApply (wp__PyTuple_FromArray a api src frac [] iv _ Hi with "Hfn").
    iPoseProof (wp_tuple_get_empty with "Hempty Hrt") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (r ->).
    iAssert (⌜live (sequence_heap w) empty⌝)%I as %Hstored.
    { iDestruct "Hseq" as "[%Hrows _]". iPureIntro.
      destruct Hexact as [Hcontents _]. rewrite /storage_contents in Hcontents.
      destruct (payloads w !! empty) as [[h phase]|] eqn:Hrow; last discriminate.
      eexists. by apply Hrows. }
    iDestruct "Harray" as "[Hitems Hrestore]". iDestruct ("Hrestore" with "Hitems") as "[Hrestore HK]".
    iPoseProof (list_retain_live token γ η ptr outside resident reserve empty w None Hstored
      with "[Hseq Hcounts Hupper Hrestore Hreserve]") as "Hretain".
    { iExists roots, pool. by iFrame. }
    iMod (saturated_retain with "Hsat Hretain") as "(Hsat & [_ Hroot] & Hw)".
    iModIntro. iApply ("Hnext" with "HK"). iFrame. by rewrite Heq.
  Qed.

  Lemma wp_tuple_result e a api rt w roots pool src frac ys iv :
    val_to_Z iv i64 = Some (Z.of_nat (length ys)) ->
    residents_live resident w -> items_live w ys ->
    fntbl_entry api (array_body a) -∗ tuple_path e a rt w ys -∗
    sequence_store γ η w roots -∗ counts (sequence_heap w) roots -∗
    upper_words ptr (sequence_heap w) -∗ loan w src frac ys -∗ reserve pool None -∗
    WP call_index api src iv {{ tuple_result w ys }}.
  Proof.
    iIntros (Hi Hr Hlive) "Hfn Hpath Hseq Hcounts Hupper Harray Hreserve".
    iDestruct (source_array_emp with "Harray") as "Harray".
    iApply (wp_tuple_result_to emp _ e a api rt w roots pool src frac ys iv Hi Hr Hlive
      with "Hfn Hpath Hseq Hcounts Hupper Harray Hreserve []").
    iIntros (v) "_ $".
  Qed.

  Lemma tuple_result_pointer w ys v :
    tuple_result w ys v -∗ ⌜is_Some (val_to_loc v)⌝.
  Proof.
    rewrite /tuple_result. destruct (decide (ys = [])).
    - iIntros "([-> _] & _)". iPureIntro. eexists. apply val_to_of_loc.
    - iIntros "[[-> _]|H]".
      + iPureIntro. eexists. apply val_to_of_loc.
      + iDestruct "H" as (x) "([-> _] & _)". iPureIntro. eexists. apply val_to_of_loc.
  Qed.

  Lemma tuple_result_contract w ys v :
    tuple_result w ys v -∗
    object_post runtime owned (tuple_materialized effects empty w ys) v.
  Proof.
    rewrite /tuple_result. destruct (decide (ys = [])) as [->|Hys].
    - iIntros "([-> %Hempty] & _ & Hroot & Hw)". iExists (Returned empty), w.
      iSplit; first done. by iApply (list_root_optional with "Hroot Hw").
    - destruct ys as [|y ys]; first done.
      iIntros "[[-> Herror]|Hsuccess]".
      + iDestruct "Herror" as (err Hfail) "Hw". iExists (Raised err), w.
        iSplit; first done. iFrame. iPureIntro. apply val_to_of_loc.
      + iDestruct "Hsuccess" as (x) "([-> %Hfresh] & _ & Hroot & Hw)".
        iExists (Returned x), (copied effects w TuplePayload x (y :: ys)).
        iSplit; first done. by iApply (list_root_optional with "Hroot Hw").
  Qed.
End Commit.
