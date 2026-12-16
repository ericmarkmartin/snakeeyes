From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell ASCIIMask UCS4Widen
  UCS4ASCII Latin1Frame Latin1Expression.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition latin_index (base index : loc) :=
  ((!{PtrOp} (Val base)) at_offset{it_layout u8, PtrOp, IntOp i64}
    (use{IntOp i64} (Val index)))%E.

Definition latin_case b := if bool_decide (byte_val b < 128) then "#7" else "#8".

Section Read.
  Context `{!refinedcG Σ}.

  Lemma read_latin_index base index d i :
    loc_in_bounds (d +ₗ i) 0 -∗
    reads_ptr (pointer_word base d ∗ integer_field index i64 i) (latin_index base index) (d +ₗ i).
  Proof.
    iIntros "#Hb !>" (Φ) "[Hbase Hindex] Hnext".
    rewrite /latin_index. iApply wp_left_operand.
    iApply (wp_read_integer with "Hindex"). iIntros (v Hv) "Hindex".
    iApply wp_right_operand. iApply (read_cursor with "Hbase"). iIntros "Hbase".
    iApply (wp_ptr_offset _ _ d _ _ i); [apply val_to_of_loc|done|by rewrite offset_loc_sz1|].
    iNext. rewrite offset_loc_sz1; last done. by iApply ("Hnext" with "[$Hbase $Hindex]").
  Qed.

  (* Load the current source byte before changing the signed index.
     The value stored in ch is a canonical uint32_t with no pointer
     provenance, including for source bytes above 127. *)
  Lemma wps_latin_read e w f d q i b Φ :
    i < max_int i64 ->
    pointer_word (lf_data f) d -∗ integer_field (lf_index f) i64 i -∗
    lf_char f ↦|it_layout u32| -∗ (d +ₗ i) ↦{q} [MByte b None] -∗
    (pointer_word (lf_data f) d -∗ integer_field (lf_index f) i64 (i + 1) -∗
      latin_loaded (lf_char f) b -∗ (d +ₗ i) ↦{q} [MByte b None] -∗
      WPs Goto (latin_case b) {{ latin_blocks e w f, Φ }}) -∗
    WPs Goto "#4" {{ latin_blocks e w f, Φ }}.
  Proof.
    rewrite -octet_encoded.
    iIntros (Hi) "Hbase Hindex Hk Hbyte Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbyte") as "#Hbound".
    iPoseProof (read_latin_index (lf_data f) (lf_index f) _ _ with "Hbound") as "#Haddr".
    latin_jump. wps_bind.
    iApply (wp_unit_convert u32 _ _ (d +ₗ i) q u8 (byte_val b) _ ltac:(by apply has_layout_loc_1)
      (val_of_Z_in_range _ _ _ _ (latin_u8 b)) (val_of_Z_in_range _ _ _ _ (latin_u32 b))
      with "Haddr [$Hbase $Hindex] Hbyte").
    iIntros "[Hbase Hindex] Hbyte".
    iApply (wps_store _ _ _ (IntOp u32) with "Hk"); first apply i2v_length.
    iIntros (Hk) "Hk". wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hindex"). iIntros (v Hv) "Hindex".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ i 1 (i+1)); [done|done|done| |].
    { have [Hlo Hhi] := val_to_Z_in_range _ _ _ Hv. change (i + 1 ∈ i64). split; lia. }
    iIntros (u Hu). iNext. iPoseProof (forget_integer with "Hindex") as "Hindex".
    iApply (wps_set_integer _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hu) with "Hindex"). iIntros "Hindex".
    wps_bind. iApply wp_left_operand.
    have Hval := val_to_of_Z _ _ _ _ (latin_u32 b).
    iApply (wp_int_local _ _ _ _ _ Hk Hval with "Hk"). iIntros "Hk".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 128 u32) 128); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ (byte_val b) 128); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (byte_val b < 128))));
      first by apply i2v_bool_Some.
    rewrite /latin_case. destruct (bool_decide (byte_val b < 128));
      by iApply ("Hnext" with "Hbase Hindex [$Hk] Hbyte").
  Qed.
End Read.
