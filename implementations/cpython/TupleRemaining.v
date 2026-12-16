From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts SequenceDispatch Collections Effects Remainder.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference Binding WithTemporary.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRuntime Increment ArrayCopyCounts TupleCollectModel SequenceTuple TupleDispatchApi
  ListExtendAccess ReferenceWrappers Fields ListDeleteRelease ReleaseCode ListExtendSource
  ListExtendView ListCollectApi ListCollectEmpty ListCollectClients.
From SnakeEyes.Examples.Collections Require Import Code.

Local Open Scope Z_scope.

Section Conversion.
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
  Implicit Types (w : sequence_world Id) (x y : Id) (xs ys : list Id) (roots : gmultiset Id).

  Variable empty : Id.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation tpl := (family_class effects TuplePayload).

  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation model := (tuple_collection effects empty base).

  Local Notation extra := (extension_extra ptr false).
  Local Notation collect := (collection_entries token γ η ptr outside resident reserve effects).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).

  (* The original handle protects the reference returned by the first
     conversion, including when the second call fails. *)
  Lemma wp_remaining_drop drop xdec w err y :
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ guarded_drop xdec -∗
    root γ y -∗ receiver (ptr y) y -∗ runtime w err -∗
    WP call_ptr drop (ptr y) {{ _, runtime w err ∗ receiver (ptr y) y }}.
  Proof.
    iIntros (Hprotect) "Hdrop Hdec Hroot Hp Hw".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc (ptr y)) with "Hdrop").
    iApply (wp_guarded_drop_with token γ η ptr outside resident reserve xdec y w err
      (receiver (ptr y) y) with "Hdec Hroot Hw [Hp]").
    iSplit; last done. iIntros (roots Hfree Hzero) "Hstore".
    iDestruct "Hp" as "[_ [Hkeep|%Hr]]".
    - iDestruct (root_present with "Hstore Hkeep") as %Hy. contradiction.
    - have Houtside := Hprotect Hr. rewrite /external_count in Hzero. lia.
  Qed.

  (* Reusing an exact tuple preserves its logical state. Iterating again
     over the original source then copies every tuple element into a list. *)
  Theorem wp_client_remaining_tuple d c client make use drop xdec none p w y h ys :
    ptr tpl = td_tuple d -> collection_layout ptr effects c ->
    live (sequence_heap w) none ->
    payloads w !! y = Some (h, Published TuplePayload ys) -> sequence_class h = tpl ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry client (impl_client_remaining_list use make drop) -∗
    tuple_entries d make -∗ copy_retain (td_newref d) -∗ collect c use none false -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ guarded_drop xdec -∗
    receiver p y -∗ extra y h ys -∗ low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_ptr client p {{ r, extra y h ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗ object_post runtime owned (collect_call model SequenceList y w) r }}.
  Proof.
    iIntros (Htuple Hlayout Hnone Hy Hclass Hclean Hsame Hprotected)
      "Hclient Hmake Hretain Huse Hdrop Hdec [-> Hp] Hextra Hnone Hw".
    iApply (wp_with_temporary_using OriginalInput client make use drop (ptr y) with "Hclient").
    iDestruct "Hextra" as (flags src frac) "(%Hflags & [Htype Hflags] & Hlen & Harray)".
    iEval (rewrite Hclass) in "Htype".
    iPoseProof (wp_sequence_reuse_tuple token γ η ptr outside resident reserve effects
      d make w y h ys Htuple Hy Hclass with "Hmake Hretain Htype Hw") as "Hfirst".
    iApply (wp_wand with "Hfirst"). iIntros (v) "(-> & Htype & Hroot & Hw)".
    iPoseProof (field_bounds with "Htype") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlow _].
    change (1 ≤ (ptr y).2) in Hlow.
    iRight. iExists (ptr y). iSplit; first by iPureIntro; split; [apply val_to_of_loc|lia].
    iSplitR; first by iApply wp_if_precond_alloc.
    iPoseProof (wp_sequence_list_call token γ η ptr outside resident reserve effects base
      c use none false (ptr y) w y h ys Hlayout Hnone Hy Hclass Hclean Hsame Hprotected
      with "Huse [$Hp] [Htype Hflags Hlen Harray] Hnone Hw") as "Hsecond"; first done.
    { iExists flags, src, frac. rewrite /extension_view /source_fields Hclass. by iFrame. }
    iApply (wp_wand with "Hsecond"). iIntros (r) "(Hextra & Hnone & Hp & Hresult)".
    iDestruct "Hresult" as (out after Hstep) "Hresult".
    rewrite /new_ref_result. destruct (encode_result (@Some Id) None out) as [item err] eqn:Henc.
    iDestruct "Hresult" as "[Hr Hw]". iSplit.
    { destruct item as [z|].
      - iDestruct "Hr" as (q Hq) "_". by iPureIntro; exists (Some q).
      - iDestruct "Hr" as %Hq. by iPureIntro; exists None. }
    iPoseProof (wp_remaining_drop _ _ _ _ _ Hprotected with "Hdrop Hdec Hroot Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hw Hp]". iFrame "Hextra Hnone Hp".
    iExists out, after. iSplit; first done. rewrite /new_ref_result Henc. by iFrame.
  Qed.

  (* Recover the general two-call contract from the stronger one-call
     effect. The intermediate root aliases the original receiver. *)
  Lemma remaining_after_tuple y w h ys r :
    payloads w !! y = Some (h, Published TuplePayload ys) -> sequence_class h = tpl ->
    (∀ z before, on_item_release effects z before before) ->
    object_post runtime owned (collect_call model SequenceList y w) r -∗
    object_post runtime owned (remaining model release y w) r.
  Proof.
    iIntros (Hy Hclass Hsame) "Hr". iDestruct "Hr" as (out after Hstep) "Hresult".
    iExists out, after. iFrame. iPureIntro. exists (Returned y), w. split.
    - by apply (proj2 (exact_tuple_call effects empty base _ _ _ _ _ _ Hy Hclass)).
    - exists after. split; first done. apply Hsame.
  Qed.
End Conversion.
