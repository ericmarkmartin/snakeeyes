From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListSlots ListSetWrite ListRegion ListMove
  ListSliceDelta ListSliceSave ListSliceCopy ListSliceMove MemMoveModel MemCopyModel ListResizeFrame ListSliceTail ListSliceExit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Rollback.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* list_resize left the old block in place. Undo memmove first and
     fill the remaining gap with the exact saved pointer bytes. *)
  Lemma wps_delete_rollback e f l base pre y post cap iv jv Φ :
    slice_layout f -> val_to_Z iv i64 = Some (Z.of_nat (length pre)) ->
    val_to_Z jv i64 = Some (Z.of_nat (length pre) + 1) ->
    Z.of_nat (length (pre ++ post)) < cap ->
    fntbl_entry (sl_memmove e) memmove_body -∗ fntbl_entry (sl_memcpy e) memcpy_body -∗
    region_bounds base (length pre) -∗ sf_low f ↦ iv -∗ move_cells f l base jv -∗
    number (sv_tail l) (tail_bytes post) -∗ slice_bytes l -∗
    pointer_word (sv_recycle l) (sv_stack l) -∗ saved_item (sv_stack l) y -∗
    sv_index l ↦|it_layout i64| -∗ list_slots token base (pre ++ post) cap -∗
    (sf_low f ↦ iv -∗ sf_high f ↦ jv -∗ number (sv_delta l) (-1) -∗
      pointer_word (sv_recycle l) (sv_stack l) -∗ slice_scratch l -∗
      list_slots token base (pre ++ y :: post) cap -∗
      WPs Goto "Error" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#18" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros (Hlayout Hi Hj Hcap) "#Hmove #Hcopy #B Hb Hcells Htail Hs [%Hr Hr] Hsaved Hk Hslots Hnext".
    locked_jump. wps_bind.
    iApply (wp_move_call _ _ _ _ _ _ post false _ Hlayout Hj ltac:(lia) with "B Hcells Htail").
    iIntros (uv Huv) "Hcells Htail".
    iPoseProof (wp_list_move_right _ _ _ pre y post _ _ Huv Hcap with "Hmove Hslots") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "Hgap".
    iDestruct "Hgap" as (old Hold) "[Hold Hclose]".
    iDestruct "Hcells" as "([%Ht Ht] & Hc & Hd)".
    iDestruct "Hs" as (sv [Hs Hsv]) "Hs".
    iDestruct "Hsaved" as "[[_ Hy] Hrestore]".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Ba".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    have [_ [Hb _]] := Hlayout.
    iApply (wp_slot_at _ _ _ _ _ _ Ht Hb Hi with "Ba Ht Hb"). iIntros "Ht Hb".
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
    have Hy : length (val_of_loc y) = 8%nat by apply val_of_loc_n_length.
    iPoseProof (wp_memcpy_bytes _ _ _ sv _ (val_of_loc y) old ltac:(by rewrite Hold Hy)
      ltac:(by rewrite Hy) with "Hcopy Hold Hy") as "Hmem".
    iApply (wp_wand with "Hmem"). iIntros (r') "(_ & Hold & Hy)".
    iPoseProof ("Hclose" with "Hold") as "Hslots".
    iPoseProof ("Hrestore" with "Hy") as "Hstack".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
    iPoseProof (number_layout with "Htail") as "Htail".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Hb Hc Hd [$Hr] [$Ht $Hs $Hstack $Htail $Hk] Hslots").
  Qed.
End Rollback.
