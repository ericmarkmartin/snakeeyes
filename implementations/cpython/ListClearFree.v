From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListWrite
  ListResizeFrame ListSlots ListClearCode ListClearFrame MemoryGC.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Free.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_free_slots e base xs cap :
    free_api (aligned_ticket token) MemDomain (cl_mem_free e) -∗
    list_slots token base xs cap -∗ WP call_ptr (cl_mem_free e) base {{ _, emp }}.
  Proof.
    iIntros "#Hfree Hslots". iDestruct "Hslots" as (old _) "Hblock".
    by iApply ("Hfree" $! base old with "Hblock").
  Qed.

  Lemma wps_clear_free e f base xs cap R :
    fntbl_entry (cl_free_items e) (impl_free_list_items (cl_mem_free e)) -∗
    free_api (aligned_ticket token) MemDomain (cl_mem_free e) -∗
    cl_self f ↦|void*| -∗ cl_resize f ↦|bool_layout| -∗ cl_i f ↦|it_layout i64| -∗
    pointer_word (cl_items f) base -∗ cl_qsbr f ↦|bool_layout| -∗
    list_slots token base xs cap -∗ R -∗
    WPs Goto "#4" {{ clear_blocks e f, clear_post f R }}.
  Proof.
    iIntros "Hfn Hfree Ha Hb Hi [%Hit Hit] Hq Hslots HR".
    clear_jump. wps_bind. iApply (wp_cast_int_bool _ _ 0); first done. iNext.
    iApply (wps_store _ _ _ BoolOp with "Hq"); first done. iIntros (Hq) "Hq".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hit with "Hit"). iIntros "Hit".
    iApply (wp_deref with "Hq"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hq".
    rewrite (mem_cast_id_bool (val_of_bool false) false ltac:(done)).
    iPoseProof (wp_free_slots with "Hfree Hslots") as "Hmem".
    iPoseProof (wp_free_list_items with "Hfn Hmem") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "_".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Hit with "Hit") as "Hit". iFrame "Ha Hb Hi Hit HR".
    iExists (val_of_bool false). by iFrame.
  Qed.
End Free.
