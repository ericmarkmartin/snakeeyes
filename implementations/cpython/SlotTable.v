From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch TypeInfo.
From SnakeEyes.CPython Require Import Fields SequenceCheck TypeSlotCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition slot_record table i := table offset{layout_of struct_PySlot_Offset}ₗ i.
Definition slot_record_expr (table b : loc) :=
  ((Val table) at_offset{layout_of struct_PySlot_Offset, PtrOp, IntOp i32}
    (use{IntOp i32} (Val b)))%E.
Definition slot_offset_expr table b field :=
  (use{IntOp i16} ((slot_record_expr table b) at{struct_PySlot_Offset} field))%E.
Definition slot_load_expr table b field (a : loc) :=
  (use{PtrOp} (UnOp (CastOp PtrOp) PtrOp
    ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
     at_offset{it_layout u8, PtrOp, IntOp i16} (slot_offset_expr table b field))))%E.

Lemma slot_dimensions :
  ly_size (layout_of struct_PySlot_Offset) = 4%nat /\
  offset_of (sl_members struct_PySlot_Offset) "slot_offset" = Some 2%nat /\
  offset_of (sl_members struct_PySlot_Offset) "subslot_offset" = Some 0%nat /\
  length cp_slot_offsets = Z.to_nat (final_slot + 1).
Proof. done. Qed.

Section Table.
  Context `{!refinedcG Σ}.

  Definition slot_short table i field x :=
    int_field (slot_record table i) struct_PySlot_Offset field i16 x.

  Definition slot_record_at table i (row : Z * Z) : iProp Σ :=
    (slot_short table i "slot_offset" row.1 ∗ slot_short table i "subslot_offset" row.2)%I.

  Definition type_slot_table table :=
    ([∗ list] i ↦ row ∈ cp_slot_offsets, slot_record_at table (Z.of_nat i) row)%I.

  Lemma slot_table_lookup table i :
    1 ≤ i ≤ final_slot ->
    type_slot_table table -∗
    ∃ row, ⌜cp_slot_offsets !! Z.to_nat i = Some row⌝ ∗ slot_record_at table i row ∗
      (slot_record_at table i row -∗ type_slot_table table).
  Proof.
    iIntros (Hi) "Htable".
    have Hlookup : is_Some (cp_slot_offsets !! Z.to_nat i).
    { apply lookup_lt_is_Some_2. rewrite (proj2 (proj2 (proj2 slot_dimensions))). lia. }
    destruct Hlookup as [row Hrow]. iExists row. iSplit; first done.
    iDestruct (big_sepL_lookup_acc (λ j r, slot_record_at table (Z.of_nat j) r) _ _ _ Hrow
      with "Htable") as "[Hrow Hback]".
    iEval (rewrite Z2Nat.id; last lia) in "Hrow".
    iEval (rewrite Z2Nat.id; last lia) in "Hback". by iFrame.
  Qed.

  Lemma read_slot_record table b v i :
    has_layout_loc b (it_layout i32) -> val_to_Z v i32 = Some i ->
    loc_in_bounds (slot_record table i) 0 -∗
    reads_ptr (b ↦ v) (slot_record_expr table b) (slot_record table i).
  Proof.
    intros Hb Hv. iIntros "#Hbound !>" (Φ) "Hb Hnext".
    rewrite /slot_record_expr. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_ptr_offset _ _ table _ _ i with "Hbound"); [apply val_to_of_loc|done|].
    iNext. by iApply "Hnext".
  Qed.

  Lemma wp_slot_short table b v i field x (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members struct_PySlot_Offset) field) ->
    has_layout_loc b (it_layout i32) -> val_to_Z v i32 = Some i ->
    b ↦ v -∗ slot_short table i field x -∗
    (∀ u, ⌜val_to_Z u i16 = Some x⌝ -∗ b ↦ v -∗ slot_short table i field x -∗ Φ u) -∗
    WP slot_offset_expr table b field {{ Φ }}.
  Proof.
    iIntros (Hfield Hb Hv) "Hb Hentry Hnext".
    iAssert (loc_in_bounds (slot_record table i) 0) as "#Hbound".
    { iDestruct "Hentry" as "[#Hb' _]". iApply (loc_in_bounds_shorten with "Hb'"). lia. }
    iPoseProof (read_slot_record _ _ _ _ Hb Hv with "Hbound") as "#Hread".
    by iApply (read_int_field _ _ _ _ _ _ _ _ Hfield with "Hread Hb Hentry Hnext").
  Qed.

  Definition slot_word h offset p : iProp Σ :=
    (⌜has_layout_loc (h +ₗ offset) void*⌝ ∗ ∃ q, (h +ₗ offset) ↦{q} val_of_loc p)%I.

  Lemma wp_slot_load table a b h v i field x p (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members struct_PySlot_Offset) field) ->
    has_layout_loc a void* -> has_layout_loc b (it_layout i32) -> val_to_Z v i32 = Some i ->
    a ↦ val_of_loc h -∗ b ↦ v -∗ slot_short table i field x -∗ slot_word h x p -∗
    (a ↦ val_of_loc h -∗ b ↦ v -∗ slot_short table i field x -∗ slot_word h x p -∗
      Φ (val_of_loc p)) -∗
    WP slot_load_expr table b field a {{ Φ }}.
  Proof.
    iIntros (Hfield Ha Hb Hv) "Ha Hb Hentry [%Hcell Hword] Hnext".
    iDestruct "Hword" as (q) "Hword".
    iPoseProof (heap_mapsto_loc_in_bounds with "Hword") as "#Hbound".
    rewrite /slot_load_expr. wp_bind.
    iApply (wp_slot_short _ _ _ _ _ _ _ Hfield Hb Hv with "Hb Hentry").
    iIntros (u Hu) "Hb Hentry".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    wp_bind. iApply (wp_ptr_offset _ _ h _ _ x); [apply val_to_of_loc|done| |].
    { rewrite offset_loc_sz1; last done. iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iNext. rewrite offset_loc_sz1; last done.
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_deref with "Hword"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hword". rewrite mem_cast_id_loc.
    iApply ("Hnext" with "Ha Hb Hentry"). iSplit; first done. by iExists q.
  Qed.
End Table.
