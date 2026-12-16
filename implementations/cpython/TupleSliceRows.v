From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Slices Construction
  SequenceStorage SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import PointerArray Slices.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool ListRuntime
  Fields SizeDispatch Probe SequenceCheck Payload TypeChecks CountedIdentity ListExtendAccess
  ArrayCopyCounts ListRetain ReferenceWrappers Retain TupleReadLoans TupleArrayFrame
  TupleAlloc TupleResult TupleSliceFrame TupleSliceBounds TupleSliceWhole TupleSliceCopy
  TupleSlice TupleSliceEntry TupleSliceSegment TupleSliceModel.

Local Open Scope Z_scope.

Record slice_path := SlicePath {
  sp_alloc : tuple_allocator;
  sp_array : tuple_array;
  sp_runtime : loc
}.

Section Rows.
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
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Local Notation tpl := (family_class effects TuplePayload).
  Local Notation result := (tuple_result token γ η ptr outside resident reserve effects empty).
  Local Notation path := (tuple_path ptr outside reserve effects empty).
  Implicit Types (w : sequence_world Id) (x : Id) (ys : list Id)
    (h : sequence_header Id) (i j : Z).

  Definition slice_copy e c w zs :=
    (fntbl_entry (cut_array e) (array_body (sp_array c)) ∗
       path (sp_alloc c) (sp_array c) (sp_runtime c) w zs)%I.

  Definition slice_services e w h ys i j :=
    if cut_reuse effects h ys i j then copy_retain (cut_retain e)
    else (∃ c, slice_copy e c w (segment ys i j))%I.

  Definition slice_output w x h ys i j v :=
    if cut_reuse effects h ys i j then
      (⌜v = val_of_loc (ptr x)⌝ ∗ root γ x ∗ runtime w None)%I
    else result w (segment ys i j) v.

  Lemma cut_compare e t w h ys i j :
    t = ptr (sequence_class h) -> ptr tpl = cut_class e ->
    live (sequence_heap w) (sequence_class h) -> live (sequence_heap w) tpl ->
    upper_words ptr (sequence_heap w) -∗
    ⌜cut_whole e t (length ys) (cut_lower i) (cut_upper (length ys) i j) =
      cut_reuse effects h ys i j⌝.
  Proof.
    iIntros (-> Heq Hactual Htpl) "Hupper".
    iDestruct (separate_headers ptr _ _ _ Hactual Htpl with "Hupper") as %Hsep.
    iPureIntro. rewrite /cut_whole /cut_reuse /same_type -Heq. f_equal.
    destruct (decide (sequence_class h = tpl)) as [Hsame|Hdiff].
    - by rewrite Hsame !bool_decide_true.
    - rewrite (bool_decide_false _ Hdiff).
      have Hne : (ptr (sequence_class h)).2 ≠ (ptr tpl).2 by intros E; apply Hdiff, Hsep.
      by rewrite (bool_decide_false _ Hne).
  Qed.

  (* CPython constructs the source pointer even for an empty interval.
     A caller can use a longer allocation if it proves the endpoint
     directly. For starts through the last item and one-past, the row
     itself supplies the required bound. *)
  Theorem wp_tuple_slice_rows e api p x q h ys flags w iv jv i j :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    slice_entries e api -∗ slice_services e w h ys i j -∗
    (⌜cut_in_range (length ys) i⌝ ∨ loc_in_bounds (cut_source p (cut_lower i)) 0) -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP slice_expr api (p,iv,jv) {{ v, reader q h ys flags p x ∗ slice_output w x h ys i j v }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl) "Hapi Hservices Haccess Hreader Hw".
    iDestruct "Hreader" as "([-> Hx] & Hpub & %Hflag & #Hb & Htype & Hflags & Hn & Hitems)".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
    iDestruct (sequence_addresses _ _ _ _ _ _ _ Hrow with "Hseq") as %[Hx Hactual].
    iDestruct (published_live with "Hseq Hpub") as %Hlive.
    iDestruct (cut_compare e _ w h ys i j eq_refl Hclass Hactual Htpl with "Hupper") as %Htest.
    iApply (wp_tuple_slice e api _ _ _ _ iv jv i j (counts (sequence_heap w) roots) _
      Hi Hj Hflag with "Hapi [] [] Hb Htype Hflags Hn Hcounts").
    - by iIntros "!>"; iApply counted_alive.
    - rewrite -Hclass. by iIntros "!>"; iApply counted_alive.
    - iIntros "Htype Hflags Hn Hcounts".
      rewrite /cut_action /slice_services /slice_output Htest.
      destruct (cut_reuse effects h ys i j).
      + iPoseProof (list_retain_live token γ η ptr outside resident reserve x w None Hx
          with "[Hseq Hcounts Hupper Hrows Hreserve]") as "Hcount".
        { iExists roots, pool. by iFrame. }
        iDestruct "Hservices" as (inc) "[Hnew Hinc]".
        iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc (ptr x)) with "Hnew").
        iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "Hcount").
        iIntros "[[_ Hroot] Hw]". iSplitR "Hroot Hw"; last by iFrame.
        rewrite /tuple_reader /list_handle /tuple_fields.
        by iFrame "Hx Hpub Hb Htype Hflags Hn Hitems".
      + iSplit.
        { iDestruct "Haccess" as "[%Hrange|Hbound]"; last done.
          iApply (cut_source_bound with "Hb Hitems"). by rewrite length_fmap. }
        iIntros (v Hv). rewrite cut_length in Hv.
        have Hselected : items_live w (segment ys i j).
        { intros y Hy. apply Hlive. exact (cut_subsequence ys i j y Hy). }
        iDestruct "Hservices" as (c) "[Harray Hpath]".
        iDestruct (cut_subarray ptr _ _ _ i j with "Hitems") as "[Hselected Hrestore]".
        iApply (wp_tuple_result_to token γ η ptr outside resident reserve effects empty
          (pointer_array (tuple_start (ptr x)) q (ptr <$> ys)) _
          (sp_alloc c) (sp_array c) (cut_array e) (sp_runtime c)
          w roots pool _ q (segment ys i j) v Hv Hr Hselected
          with "Harray Hpath Hseq Hcounts Hupper [Hrows Hselected Hrestore] Hreserve").
        { iFrame "Hselected". iIntros "Hsource". iFrame "Hrows". by iApply "Hrestore". }
        iIntros (r) "Hitems $". rewrite /tuple_reader /list_handle /tuple_fields.
        by iFrame "Hx Hpub Hb Htype Hflags Hn Hitems".
  Qed.
End Rows.
