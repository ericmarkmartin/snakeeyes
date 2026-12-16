From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Slices Construction
  SequenceStorage SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Sequence Slices Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSetRelease
  ArrayCopyCounts ListExtendAccess TupleReadLoans TupleResult TupleCollectModel TupleSliceFrame
  TupleSliceBounds TupleSliceCopy TupleSliceEntry TupleSliceModel TupleSliceRows.

Local Open Scope Z_scope.

Section API.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable empty : Id.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation reader := (tuple_reader γ η ptr resident).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation tpl := (family_class effects TuplePayload).
  Local Notation services := (slice_services ptr outside reserve effects empty).
  Local Notation output := (slice_output token γ η ptr outside resident reserve effects empty).
  Implicit Types (w : sequence_world Id) (x : Id) (ys : list Id)
    (h : sequence_header Id) (i j : Z).

  Lemma slice_output_contract w x h ys i j v :
    output w x h ys i j v -∗ object_post runtime owned (cut_outcome effects empty w x h ys i j) v.
  Proof.
    rewrite /slice_output /cut_outcome /object_post.
    destruct (cut_reuse effects h ys i j).
    - iIntros "(-> & Hroot & Hw)". iExists (Returned x), w. iSplit; first done.
      by iApply (list_root_optional with "Hroot Hw").
    - iApply tuple_result_contract.
  Qed.

  Theorem wp_tuple_slice_cut e api p x q h ys flags w iv jv i j :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    slice_entries e api -∗ services e w h ys i j -∗
    (⌜cut_in_range (length ys) i⌝ ∨ loc_in_bounds (cut_source p (cut_lower i)) 0) -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP slice_expr api (p,iv,jv) {{ sequence_result runtime (reader q h ys flags) owned p x
      (cut_outcome effects empty w x h ys i j) }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl) "Hapi Hservices Haccess Hreader Hw".
    iPoseProof (wp_tuple_slice_rows token γ η ptr outside resident reserve effects empty
      e api p x q h ys flags w iv jv i j Hi Hj Hclass Htpl
      with "Hapi Hservices Haccess Hreader Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hresult]".
    by iApply (slice_output_contract with "Hresult").
  Qed.

  (* No allocation, GC or empty-cache premises for reuse, even when the
     upper bound is negative on an empty exact receiver. *)
  Theorem wp_tuple_slice_reuse e api p x q h ys flags w iv jv i j :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    ptr tpl = cut_class e -> sequence_class h = tpl -> i ≤ 0 -> (length ys ≤ j ∨ ys = []) ->
    slice_entries e api -∗ copy_retain (cut_retain e) -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP slice_expr api (p,iv,jv) {{ v, reader q h ys flags p x ∗
      ⌜v = val_of_loc (ptr x)⌝ ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hj Hclass Htype Hlo Hspan) "Hapi Hretain Hreader Hw".
    have Hreuse : cut_reuse effects h ys i j = true by apply cut_reuse_iff.
    iAssert (⌜live (sequence_heap w) tpl⌝)%I as %Htpl.
    { iDestruct "Hreader" as "(_ & Hpub & _)".
      iDestruct "Hw" as (roots pool Hr) "[Hseq _]".
      iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
      iDestruct (sequence_addresses _ _ _ _ _ _ _ Hrow with "Hseq") as %[_ Hactual].
      by rewrite Htype in Hactual. }
    iPoseProof (wp_tuple_slice_rows token γ η ptr outside resident reserve effects x
      e api p x q h ys flags w iv jv i j Hi Hj Hclass Htpl
      with "Hapi [Hretain] [] Hreader Hw") as "Hrun".
    { by rewrite /slice_services Hreuse. }
    { iLeft. iPureIntro. rewrite /cut_in_range /cut_lower. lia. }
    by iEval (rewrite /slice_output Hreuse) in "Hrun".
  Qed.

  Variable base : slice_model (sequence_world Id) Id loc.
  Local Notation model := (tuple_slice_model effects empty base).

  Theorem wp_PyTuple_GetSlice_storage e api p x q h ys flags w iv jv i j :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    (exact_empty effects x w -> x = empty) -> cut_in_range (length ys) i ->
    slice_entries e api -∗ services e w h ys i j -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP slice_expr api (p,iv,jv) {{ sequence_result runtime (reader q h ys flags) owned p x
      (slice_get model (PayloadSlice TuplePayload) x i j w) }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl Hcanonical Hrange) "Hapi Hservices Hreader Hw".
    iAssert (⌜payloads w !! x = Some (h, Published TuplePayload ys)⌝)%I as %Hrow.
    { iDestruct "Hreader" as "(_ & Hpub & _)".
      iDestruct "Hw" as (roots pool Hr) "[Hseq _]". by iApply (payload_lookup with "Hseq Hpub"). }
    iPoseProof (wp_tuple_slice_cut e api p x q h ys flags w iv jv i j Hi Hj Hclass Htpl
      with "Hapi Hservices [] Hreader Hw") as "Hrun"; first by iLeft.
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hresult]".
    iDestruct "Hresult" as (out after Hout) "Hrefs". iExists out, after.
    iFrame. iPureIntro. exact (cut_refines_slice effects empty base w x h ys i j out after
      Hrow Hcanonical Hout).
  Qed.
End API.
