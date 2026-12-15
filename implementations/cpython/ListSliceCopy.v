From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody MemCopyModel
  ListSetWrite ListSlots ListSliceSave.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Copy.
  Context `{!refinedcG Σ}.

  Definition saved_item (stack y : loc) : iProp Σ :=
    (pointer_word stack y ∗ (stack ↦ val_of_loc y -∗ stack ↦|mk_array_layout void* 8|))%I.

  Lemma open_recycle_stack (stack y : loc) :
    stack ↦|mk_array_layout void* 8| -∗
    ∃ old, ⌜length old = length (val_of_loc y)⌝ ∗ stack ↦ old ∗
      (stack ↦ val_of_loc y -∗ saved_item stack y).
  Proof.
    iDestruct 1 as (bytes Hlen Hl) "Hbytes". change (length bytes = 64%nat) in Hlen.
    have Htake : length (take 8 bytes) = 8%nat by rewrite length_take; lia.
    have Hy : length (val_of_loc y) = 8%nat by apply val_of_loc_n_length.
    iEval (rewrite -{1}(take_drop 8 bytes) heap_mapsto_app Htake) in "Hbytes".
    iDestruct "Hbytes" as "[Hslot Hrest]".
    iExists (take 8 bytes). iFrame "Hslot". iSplit; first by rewrite Hy.
    iIntros "Hy". iSplitL "Hy"; first by iFrame.
    iIntros "Hy". iExists (val_of_loc y ++ drop 8 bytes)%list.
    iSplit; first by iPureIntro; rewrite /has_layout_val length_app length_drop Hy Hlen; done.
    rewrite heap_mapsto_app Hy. by iFrame.
  Qed.

  Lemma wp_slot_at a t v base i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc t (it_layout i64) -> val_to_Z v i64 = Some i ->
    loc_in_bounds (base offset{void*}ₗ i) 0 -∗ a ↦ val_of_loc base -∗ t ↦ v -∗
    (a ↦ val_of_loc base -∗ t ↦ v -∗ Φ (val_of_loc (base offset{void*}ₗ i))) -∗
    WP ((use{PtrOp} (Val a)) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val t)))%E {{ Φ }}.
  Proof.
    iIntros (Ha Ht Hv) "#Hbounds Ha Ht Hnext".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Ht Hv with "Ht"). iIntros "Ht".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    by iApply ("Hnext" with "Ha Ht").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_delete_copy e f l base xs cap iv i y Φ :
    slice_layout f -> val_to_Z iv i64 = Some i -> at_index xs i = Some y ->
    fntbl_entry (sl_memcpy e) memcpy_body -∗ list_slots token base xs cap -∗
    sf_low f ↦ iv -∗ pointer_word (sv_item l) base -∗ slice_bytes l -∗
    pointer_word (sv_recycle l) (sv_stack l) -∗ sv_stack l ↦|mk_array_layout void* 8| -∗
    number (sv_delta l) (-1) -∗
    (list_slots token base xs cap -∗ sf_low f ↦ iv -∗ pointer_word (sv_item l) base -∗
      slice_bytes l -∗ pointer_word (sv_recycle l) (sv_stack l) -∗ saved_item (sv_stack l) y -∗
      number (sv_delta l) (-1) -∗ WPs Goto "#16" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#27" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros ([_ [Ha _]] Hi Hindex) "#Hcopy Hslots Ha [%Ht Ht] Hs [%Hr Hr] Hstack Hd Hnext".
    iDestruct "Hs" as (sv [Hs Hsv]) "Hs".
    iDestruct "Hd" as (dv [Hd Hdv]) "Hd".
    iDestruct (list_slots_replace token _ _ _ _ _ y Hindex with "Hslots")
      as "(_ & Hy & Hclose)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hy") as "#B".
    iDestruct (open_recycle_stack _ y with "Hstack") as (old Hlen) "[Hold Hstack]".
    locked_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply (wp_slot_at _ _ _ _ _ _ Ht Ha Hi with "B Ht Ha"). iIntros "Ht Ha".
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
    have Hy : length (val_of_loc y) = 8%nat by apply val_of_loc_n_length.
    iPoseProof (wp_memcpy_bytes _ _ _ sv _ _ _ Hlen ltac:(by rewrite Hy)
      with "Hcopy Hold Hy") as "Hmem".
    iApply (wp_wand with "Hmem"). iIntros (r) "(_ & Hold & Hy)".
    iPoseProof ("Hstack" with "Hold") as "Hsaved".
    iPoseProof ("Hclose" with "Hy") as "Hslots".
    have Hsame : replace_at xs i y = xs by apply take_drop_middle, at_index_lookup.
    iEval (rewrite Hsame) in "Hslots".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. locked_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hd Hdv with "Hd"). iIntros "Hd". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply ("Hnext" with "Hslots Ha [$Ht] [Hs] [$Hr] Hsaved [Hd]");
      [done|iExists sv|done|iExists dv]; by iFrame.
  Qed.
End Copy.
