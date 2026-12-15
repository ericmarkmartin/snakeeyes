From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Slices Status Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts
  NoMemoryGuard GCTrackFrame ReserveState ReserveHeap MemoryGC SizeDispatch SequenceCheck
  ListCells ListSlots ListResizeFrame
  ListSliceFrame ListSliceDelete ListSliceShrink ListSlicePost ListServices
  ListClearFrame ListClearLoop ListClear ListRegion ListMove ListSliceService.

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
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable model : slice_model (sequence_world Id) Id loc.
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation drop_api := (decref_spec runtime owned release).
  Local Notation postcondition := (splice_post model runtime receiver true).

  Definition list_delete_entries env r e c api : iProp Σ :=
    (delete_entries e api ∗ resize_entries env r ∗ shrink_ready token reserve model r ∗
     clear_entries c (sl_clear e) ∗ free_api (aligned_ticket token) MemDomain (cl_mem_free c) ∗
     list_release_entries token γ η ptr outside resident reserve effects (sl_xdecref e))%I.

  (* PyList_SetSlice(p, i, i+1, NULL) on a published list, for any
     existing position. Neither a fixed capacity nor a second owner of
     the removed object is required. The result uses the splice API's
     ordinary success and exception postcondition. *)
  Theorem wp_delete_one env r e c api :
    arrays model = storage_arrays effects ->
    (∀ z mid, on_item_release effects z mid mid) ->
    (∀ z mid after, on_item_release effects z mid after -> cleanup model [z] mid after) ->
    signed_blocks token -> sl_resize e = resize_api r -> cl_xdecref c = sl_xdecref e ->
    list_delete_entries env r e c api -∗
    □ ∀ p iv jv x items i y w, ⌜val_to_Z iv ssize_t = Some i⌝ -∗
      ⌜val_to_Z jv ssize_t = Some (i+1)%Z⌝ -∗
      ⌜contents (arrays model) ListPayload w x = Some items⌝ -∗
      ⌜at_index items i = Some y⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_set_args p iv jv NULL_loc)
        {{ postcondition p x i (i+1)%Z None w }}.
  Proof.
    intros Hmodel Hsame Hcleanup Hsigned Hapi Hdec.
    iIntros "(#Hdelete & #Hresize & #Hready & #Hclear & #Hfree & Hrelease)".
    iPoseProof (wp_list_release _ _ _ _ _ _ _ _ _ Hsame with "Hrelease") as "#Hdrop".
    iIntros "!>" (p iv jv x items i y w Hi Hj Hitems Hindex) "Hp Hw".
    destruct (split_index _ _ _ Hindex) as (pre & post & -> & ->).
    iDestruct "Hw" as (roots pool Hlive) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hlive with "Hseq Hp") as %[-> _].
    have Hlookup := Hitems. rewrite Hmodel in Hlookup.
    iDestruct (open_list_row _ _ _ _ _ _ _ Hlookup with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iDestruct (list_payload_bound _ _ _ _ Hsigned with "Hslots") as %Hbound.
    rewrite length_fmap in Hbound.
    set n := Z.of_nat (length (pre ++ y :: post)).
    have Hsize : n = Z.of_nat (length ((ptr <$> pre) ++ ptr y :: (ptr <$> post))).
    { by rewrite -fmap_cons -fmap_app length_fmap. }
    have Hi' : val_to_Z iv i64 = Some (Z.of_nat (length (ptr <$> pre))) by rewrite length_fmap.
    have Hj' : val_to_Z jv i64 = Some (Z.of_nat (length (ptr <$> pre)) + 1)
      by rewrite length_fmap.
    have Htail : tail_bytes (ptr <$> post) ≤ max_int i64.
    { rewrite /tail_bytes length_fmap. rewrite length_app length_cons in Hbound. lia. }
    iEval (rewrite fmap_app fmap_cons) in "Hslots".
    iApply (wp_PyList_SetSlice_one token e api _ _ _ base _ _ _ n cap _ _ _
      Hflag Hi' Hj' Hsize Htail with "Hdelete Htype Hflags Hheader Hslots").
    iIntros "Htype Hflags".
    iApply (deletion_ready token γ η ptr outside resident reserve effects model
      env r e c w x header pre y post pool base n cap flags Hmodel Hitems Hcleanup
      Hapi Hdec eq_refl ltac:(unfold n; lia) Hflag
      with "Hresize Hready Hclear Hfree Hdrop Hp [Hseq Hcounts Hupper Hpub Hrest]
        Hpool Htype Hflags").
    iExists roots. by iFrame.
  Qed.
End API.
