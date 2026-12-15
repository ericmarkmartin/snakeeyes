From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Array Ternary Status.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime IndexedCode IndexBounds IndexError IndexRead UnsignedIndex
  ListSetFrame ListSetWrite ListSetError ListSet ListSetCounts ListSetRelease.

Local Open Scope Z_scope.

Section ListSet.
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
  Local Notation owned := (counted_owned γ ptr).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).

  Lemma wp_PyList_SetItem_index env msg xdec api p iv q items x y w i :
    val_to_Z iv ssize_t = Some i -> contents arrays ListPayload w x = Some items ->
    fntbl_entry api (setitem_body env msg xdec) -∗ array_checks env -∗
    valid_index_at (idx_valid env) i -∗ decref_spec runtime owned release xdec -∗
    assignment_globals runtime env msg -∗ assignment_setter arrays runtime env msg -∗
    receiver p x -∗ optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None -∗
    WP call_three api p iv q {{ list_write_post runtime receiver (list_replace arrays x items w i y) p x }}.
  Proof.
    iIntros (Hiv Hitems) "#Hapi #Hchecks #Hguard #Hdrop #Hglobals #Hset Hp Hy Hw".
    iDestruct "Hy" as (v [Hv Hnz]) "[-> Hy]".
    rewrite val_to_of_loc in Hv. injection Hv as ->.
    iDestruct "Hw" as (roots pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> _].
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    have Hsize : Z.of_nat (length items) = Z.of_nat (length (ptr <$> items)) by rewrite length_fmap.
    iApply (wp_PyList_SetItem_at token env msg xdec api (ptr x) (ptr (sequence_class header))
      flags base (ptr <$> items) (length items) cap iv i (ptr y) _ Hflag Hiv Hsize
      with "Hapi Hchecks Hguard Htype Hflags Hheader Hslots").
    rewrite /setitem_continuation at_index_fmap.
    destruct (at_index items i) as [old|] eqn:Hindex.
    - iIntros "Htype Hflags Hheader Hslots". iApply fupd_wp.
      iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
      { iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
      iAssert (⌜y ∈ roots⌝)%I as %Hy.
      { iDestruct "Hseq" as "(_ & Hstore & _)". by iApply (root_present with "Hstore Hy"). }
      iDestruct (transfer_replace _ _ _ _ _ y _ _ _ _ Hx Hindex Hy
        with "Hcounts Hupper") as "[Hcounts Hupper]".
      iMod (replace_list effects _ _ _ _ _ _ _ _ _ y Hindex with "Hseq Hpub Hy")
        as "(Hseq & Hpub & Hold & %Hcommit)".
      iAssert (stored_list token ptr x header (replace_at items i y))
        with "[Htype Hflags Hheader Hslots]" as "Hentry".
      { iExists base, cap, flags. rewrite (replace_at_length _ _ y _ Hindex) replace_at_fmap. by iFrame. }
      iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
      set mid := put_payload w x header (Published ListPayload (replace_at items i y)).
      iAssert (runtime mid None) with "[Hseq Hcounts Hupper Hrows Hreserve]" as "Hw".
      { iExists (exchanged roots y (Some old)), pool.
        iSplit; first by iPureIntro; apply residents_put. by iFrame. }
      iDestruct (list_root_optional with "Hold Hw") as "[Hold Hw]".
      iModIntro. iPoseProof ("Hdrop" with "Hold Hw") as "Hrelease".
      iApply (wp_wand with "Hrelease"). iIntros (v) "Hafter".
      iDestruct "Hafter" as (after Hreleased) "Hw".
      iFrame "Hp". iExists (Returned tt), after.
      iSplit; first by iPureIntro; apply Hcommit. by iFrame.
    - iIntros "Htype Hflags Hheader Hslots".
      iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow
        with "Hpub [Htype Hflags Hheader Hslots] Hrest") as "Hrows".
      { iExists base, cap, flags. by iFrame. }
      iAssert (runtime w None) with "[Hseq Hcounts Hupper Hrows Hreserve]" as "Hw".
      { iExists roots, pool. by iFrame. }
      iDestruct (list_root_optional with "Hy Hw") as "[Hy Hw]".
      iPoseProof ("Hdrop" with "Hy Hw") as "Hrelease".
      iApply (wp_wand with "Hrelease"). iIntros (v) "Hmid".
      iDestruct "Hmid" as (mid Hreleased) "Hw".
      iPoseProof (wp_setitem_error with "Hglobals Hset Hw") as "Herror".
      iApply (wp_wand with "Herror"). iIntros (ignored) "Hafter".
      iDestruct "Hafter" as (e after Hfailure) "Hw".
      iFrame "Hp". iExists (Raised e), after.
      iSplit; first by iPureIntro; eapply Invalid. by iFrame.
  Qed.

  (* The raw body and all three type/size checks are shared by both
     guard specializations. The error globals are read only on a miss. *)
  Definition list_set_entries env msg xdec api : iProp Σ :=
    (fntbl_entry api (setitem_body env msg xdec) ∗ array_checks env ∗
      list_release_entries token γ η ptr outside resident reserve effects xdec ∗
      assignment_globals runtime env msg ∗ assignment_setter arrays runtime env msg)%I.

  Theorem wp_PyList_SetItem_nonnegative env msg xdec api p iv q items x y w i :
    (∀ z s, on_item_release effects z s s) ->
    0 ≤ i -> val_to_Z iv ssize_t = Some i -> contents arrays ListPayload w x = Some items ->
    list_set_entries env msg xdec api -∗ fntbl_entry (idx_valid env) impl_valid_index -∗
    receiver p x -∗ optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None -∗
    WP call_three api p iv q {{ list_write_post runtime receiver (list_replace arrays x items w i y) p x }}.
  Proof.
    iIntros (Hsame Hi Hiv Hitems) "(Ha & Hck & Hrel & Hg & Hs) Hv Hp Hy Hw".
    iApply (wp_PyList_SetItem_index _ _ _ _ _ _ _ _ _ _ _ _ Hiv Hitems
      with "Ha Hck [Hv] [Hrel] Hg Hs Hp Hy Hw").
    - by iApply (wp_valid_index_nonnegative with "Hv").
    - by iApply (wp_list_release with "Hrel").
  Qed.

  Theorem wp_PyList_SetItem env msg xdec api :
    (∀ x w, on_item_release effects x w w) ->
    list_set_entries env msg xdec api -∗ fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    list_set_spec arrays runtime receiver owned api.
  Proof.
    iIntros (Hsame) "(#Ha & #Hck & Hrel & #Hg & #Hs) Hv".
    iPoseProof (wp_unsigned_index with "Hv") as "#Hguard".
    iPoseProof (wp_list_release _ _ _ _ _ _ _ _ _ Hsame with "Hrel") as "#Hdrop".
    iIntros "!>" (p iv q items x y w i Hiv Hitems) "Hp Hy Hw".
    iApply (wp_PyList_SetItem_index _ _ _ _ _ _ _ _ _ _ _ _ Hiv Hitems
      with "Ha Hck [] Hdrop Hg Hs Hp Hy Hw"). by iApply "Hguard".
  Qed.
End ListSet.
