From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Ssize Stack Unary.
From SnakeEyes.CPython Require Import Fields Increment ReferenceCode ReferenceWrappers
  ListCells ListTake ListSlots ListInsertFrame ListClip ListShiftOps ListInsertGap.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Commit.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_insert_commit env e f p q k base xs n cap j (Φ : val -> iProp Σ) :
    has_layout_loc (ins_self f) void* -> has_layout_loc (ins_value f) void* ->
    n = Z.of_nat (length xs) -> n ≤ max_int i64 -> n < cap ->
    fntbl_entry (append_newref env) (impl__Py_NewRef (append_inc env)) -∗
    fntbl_entry (append_inc env) impl_Py_INCREF -∗ low_count q k -∗
    list_items p base -∗ list_slots token base xs cap -∗
    ins_self f ↦ val_of_loc p -∗ number (ins_where f) (clip_insert n j) -∗
    ins_value f ↦ val_of_loc q -∗ ins_i f ↦|it_layout i64| -∗
    ins_items f ↦|void*| -∗ number (ins_n f) n -∗
    (low_count q (incremented k) -∗ list_items p base -∗
      list_slots token base (insert_at xs j q) cap -∗ Φ (i2v 0 i32)) -∗
    WPs Goto "#4" {{ ins_blocks env e f, ins_post f Φ }}.
  Proof.
    iIntros (Ha Hc Hn Hmax Hroom) "#Hnew #Hinc Hcount Hitems Hslots Ha Hj Hc Hi Ht Hn HΦ".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
    ins_jump. wps_bind.
    iApply ("Harray" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
    iIntros (Ht) "Ht". wps_bind.
    iApply (wp_previous_index _ n _ ltac:(lia) with "Hn"). iIntros (iv Hiv) "Hn".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hiv).
    iIntros (Hi) "Hi".
    iApply (wps_insert_gap _ _ _ _ _ _ _ _ j q _ Ht Hn Hmax Hroom with "Ht Hj [Hi] Hslots").
    { iExists iv. by iFrame. }
    iIntros "Ht Hj Hi Hgap Hclose".
    iAssert (loc_in_bounds (base offset{void*}ₗ clip_insert n j) 0) as "#Bslot".
    { iDestruct "Hgap" as (v _ _) "Hv". by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    iPoseProof (read_local _ q Hc) as "#Hvalue".
    iPoseProof (read_cast with "Hvalue") as "#Harg".
    ins_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "Hc"). iIntros "Hc".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc q) with "Hnew").
    iPoseProof (wp_Py_INCREF with "Hinc Hcount") as "Hretain".
    iApply (wp_wand with "Hretain"). iIntros (r) "Hcount".
    set v := val_of_loc q. wps_bind.
    iApply (wp_slot_address _ _ _ _ _ Ht with "Bslot Ht Hj"). iIntros "Ht Hj".
    iApply (wps_store _ _ _ PtrOp with "Hgap"); first apply val_of_loc_n_length.
    iIntros "_ Hq". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (number_layout with "Hj") as "Hj".
    iPoseProof (number_layout with "Hn") as "Hn".
    rewrite /ins_post. iFrame "Ha Hj Hc Hi Ht Hn".
    by iApply ("HΦ" with "Hcount Hitems (Hclose Hq)").
  Qed.
End Commit.
