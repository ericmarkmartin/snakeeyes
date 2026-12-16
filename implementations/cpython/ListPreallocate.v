From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Ssize Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread TruthOps
  GCAlloc MemoryGC IndexedFrame ListCells ListSlots ListResizeFrame ListExtendCode
  ListExtendSpace ListPreallocateArithmetic ListPreallocateMemory.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Preallocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_list_preallocate_exact api malloc error p nv n (R S : iProp Σ) :
    val_to_Z nv i64 = Some n -> 0 < n < max_int i64 ->
    fntbl_entry api (impl_list_preallocate_exact error malloc) -∗
    malloc_api (aligned_ticket token) MemDomain malloc -∗
    list_header p NULL_loc 0 0 -∗
    ((WP Call (Val error) [] {{ _, R }}) ∧ S) -∗
    WP call_index api p nv
      {{ extension_adjust token p NULL_loc [] 0 0 (exact_slots n) R S }}.
  Proof.
    iIntros (Hnv Hn) "Hapi #Hmalloc Hheader Hafter".
    iApply (wp_indexed_frame (impl_list_preallocate_exact error malloc) "self" "size" _ _ _ _ _
      eq_refl eq_refl Hnv with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlocals.
    destruct locals as [|i [|? ?]]; try discriminate. iDestruct "Hlocals" as "[Hi _]".
    indexed_jump. wps_bind.
    iApply (wp_exact_expr _ _ _ _ Hb Hnv Hn with "Hb"). iIntros (u Hu) "Hb".
    iPoseProof (forget_int _ _ _ _ Hb Hnv with "Hb") as "Hb".
    iApply (wps_store _ _ _ (IntOp i64) with "Hb"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (_) "Hb".
    have Hm : 0 < exact_slots n ≤ max_int i64 by have H := exact_slots_bounds n; lia.
    wps_bind. iApply (wp_exact_malloc token _ _ _ _ _ Hb Hu Hm with "Hmalloc Hb").
    iIntros (v base Hv) "Hb Hslots".
    iApply (wps_store _ _ _ PtrOp with "Hi"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hi) "Hi". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hi Hv with "Hi"). iIntros "Hi".
    rewrite /preallocated. destruct (decide (base = NULL_loc)) as [->|Hbase].
    - iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      indexed_jump. wps_bind. iDestruct "Hafter" as "[Hreport _]".
      iApply (wp_wand with "Hreport"). iIntros (ignored) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hu with "Hb") as "Hb".
      iPoseProof (forget_reference _ _ _ Hi Hv with "Hi") as "Hi".
      rewrite /indexed_post /indexed_locals /=. iFrame "Ha Hb Hi". iLeft.
      iFrame "Hheader HR". iSplit; first done. by iApply list_slots_empty.
    - have -> := malloc_live_result _ _ Hv Hbase.
      iAssert (loc_in_bounds base 0) as "#Hlive".
      { iPoseProof (slots_address with "Hslots") as "H".
        iEval (rewrite decide_False; last done) in "H". done. }
      iApply (wp_test_nonnull with "Hlive"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct "Hheader" as "(Hsize & Hcap & Hitems)".
      iPoseProof (read_local _ _ Ha) as "#Hself".
      indexed_jump. indexed_jump. wps_bind.
      iApply (wp_ptr_local _ _ _ Hi with "Hi"). iIntros "Hi".
      iApply (wps_list_items with "Hself Ha Hitems"). iIntros "Ha Hitems".
      wps_bind. iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hb"). iIntros "Hb".
      iApply (wps_list_number _ _ _ struct_listobject "allocated" 0 u (exact_slots n)
        with "Hself Ha Hcap"); [by eexists|done|].
      iIntros "Ha Hcap". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hu with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hi with "Hi") as "Hi".
      rewrite /indexed_post /indexed_locals /=. iFrame "Ha Hb Hi". iRight.
      iSplit; first done. iExists base. iDestruct "Hafter" as "[_ HS]". by iFrame.
  Qed.
End Preallocate.
