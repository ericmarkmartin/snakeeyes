From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  UTF8ViewASCII ByteArrayNewCode ByteArrayNewFrame ByteArrayNewStorage ByteArrayNewFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section EndByte.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* Even when the caller requested uninitialized storage, the
     constructor writes a zero byte just beyond its logical length. *)
  Lemma wps_array_end e a b c d p base src n alloc Φ :
    array_set_size e -∗ loc_in_bounds p 56 -∗
    pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    integer_field c i64 alloc -∗ pointer_word d p -∗
    array_remaining p -∗ pointer_word (p +ₗ 32) base -∗
    (base +ₗ n) ↦|it_layout u8| -∗
    (array_record p (Z.of_nat n) alloc base -∗
      (base +ₗ n) ↦ [zero_byte] -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#8" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros "#Hset #Hp Ha Hb Hc Hd Hremaining Hdata Hzero Hnext".
    iPoseProof (read_array_base d p base with "Hp") as "#Hbase".
    have Heq : (base offset{it_layout u8}ₗ Z.of_nat n) = base +ₗ n.
    { change (base +ₗ (1 * Z.of_nat n) = base +ₗ n). by rewrite Z.mul_1_l. }
    iAssert (loc_in_bounds (base +ₗ n) 0) as "#Hend".
    { iDestruct "Hzero" as (old) "(_ & _ & Hraw)". by iApply heap_mapsto_loc_in_bounds_0. }
    iEval (rewrite -Heq) in "Hend". array_new_jump.
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 u8) 0); [done|done|]. iNext.
    wps_bind. wp_bind. iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply ("Hbase" with "[$Hd $Hdata]"). iIntros "[Hd Hdata]".
    iApply (wp_ptr_offset _ _ _ _ _ (Z.of_nat n) with "Hend"); [apply val_to_of_loc|done|]. iNext.
    rewrite Heq. iApply (wps_store _ _ _ (IntOp u8) with "Hzero"); first done.
    iIntros (_) "Hzero". have Hz : [zero_byte] = i2v 0 u8 := terminated_scan [].
    iEval (rewrite -Hz) in "Hzero".
    iApply (wps_finish_array with "Hset Hp Ha Hb Hc Hd Hremaining Hdata").
    iIntros "Hrow". by iApply ("Hnext" with "Hrow Hzero").
  Qed.
End EndByte.
