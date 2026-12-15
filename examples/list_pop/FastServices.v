From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListDeleteRelease
  ListSliceFrame ListSliceDelete ListResizeFrame ReferenceWrappers ReleaseCode ListSliceExit
  ListSliceCode ListSliceDispatch MemMoveModel MemCopyModel.
From SnakeEyes.Examples.ListPop Require Import ReadBounds Protected UseResult Hit.

Section Table.
  Context `{!refinedcG Σ}.

  (* The generated slice helper, its null cleanup path and the API used
     by the caller share the same Py_XDECREF implementation. *)
  Definition fast_delete splice dec : iProp Σ :=
    (∃ env r e, ⌜sl_resize e = resize_api r⌝ ∗
      delete_entries e splice ∗ resize_entries env r ∗
      fntbl_entry dec (impl_Py_DecRef (sl_xdecref e)) ∗
      □ guarded_drop (sl_xdecref e))%I.

  Lemma fast_delete_entries splice dec env r e step dealloc check :
    sl_resize e = resize_api r ->
    slice_dispatch e splice -∗ fntbl_entry (sl_locked e) (slice_locked e) -∗
    fntbl_entry (ListSliceFrame.sl_size e) impl_Py_SIZE -∗
    fntbl_entry (sl_memmove e) memmove_body -∗ fntbl_entry (sl_memcpy e) memcpy_body -∗
    resize_entries env r -∗ fntbl_entry dec (impl_Py_DecRef (sl_xdecref e)) -∗
    fntbl_entry (sl_xdecref e) (ReleaseCode.impl_Py_XDECREF step) -∗
    fntbl_entry step (ReleaseCode.impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ fast_delete splice dec.
  Proof.
    iIntros (Hapi) "Hapi Hlocked Hsize Hmove Hcopy Hresize Hdec #Hx #Hstep #Hcheck".
    iExists env, r, e. iFrame "Hresize Hdec". iSplit; first done.
    iSplitL.
    - rewrite /delete_entries. iFrame. by iApply wp_slice_null_drop.
    - iModIntro. iExists step, dealloc, check. by iFrame "#".
  Qed.
End Table.

Section Fast.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation owned := (tested_reference γ ptr).
  Variable effects : sequence_effects Id loc.
  Variable w : sequence_world Id.
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).

  (* This release is justified even if a length callback has changed
     the list again. The outside reference remains in every world. *)
  Lemma guarded_cleanup dec xdec z mid :
    (0 < outside z)%nat -> (∀ s, on_item_release effects z s s) ->
    fntbl_entry dec (impl_Py_DecRef xdec) -∗ guarded_drop xdec -∗
    release_on runtime owned release (popped z w mid) w dec.
  Proof.
    iIntros (Houtside Hsame) "Hdec Hdrop". iIntros (h y earlier after err Hfirst _) "[[-> Hroot] _] Hw".
    destruct Hfirst as (_ & [= ->] & _).
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hdec").
    iPoseProof (wp_guarded_drop token γ η ptr outside resident reserve xdec z after err
      with "Hdrop Hroot Hw") as "H".
    { rewrite /external_count. lia. }
    iApply (wp_wand with "H"). iIntros (_) "Hw". iExists after. iFrame.
    iPureIntro. split; first by apply Hsame. done.
  Qed.

  Lemma fast_cleanup splice dec z mid :
    (0 < outside z)%nat -> (∀ s, on_item_release effects z s s) ->
    fast_delete splice dec -∗ fast_delete splice dec ∗
      release_on runtime owned release (popped z w mid) w dec.
  Proof.
    iIntros (Houtside Hsame) "H".
    iDestruct "H" as (env r e Hresize) "(Hslice & Hresize & #Hdec & #Hdrop)".
    iSplitL; last by iApply (guarded_cleanup _ _ z mid Houtside Hsame with "Hdec Hdrop").
    iExists env, r, e. by iFrame "Hslice Hresize Hdec Hdrop".
  Qed.
End Fast.
