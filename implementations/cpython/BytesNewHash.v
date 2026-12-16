From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen IndexedFrame
  UTF8ViewASCII BytesNewCode BytesNewFrame BytesNewRow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma bytes_header_layout p :
  p at{struct_bytesobject}ₗ "ob_shash" = p +ₗ 24 ∧
  p at{struct_bytesobject}ₗ "ob_sval" = p +ₗ 32 ∧
  ly_size struct_bytesobject = 40%nat.
Proof. done. Qed.

Section Fields.
  Context `{!refinedcG Σ}.

  Theorem wp_set_ob_shash api p v n :
    val_to_Z v i64 = Some n -> fntbl_entry api impl_set_ob_shash -∗
    loc_in_bounds p 40 -∗ (p +ₗ 24) ↦|it_layout i64| -∗
    WP call_index api p v {{ _, integer_field (p +ₗ 24) i64 n }}.
  Proof.
    iIntros (Hv) "Hfn #Hbound Hhash".
    iApply (wp_indexed_frame impl_set_ob_shash "a" "hash" _ _ _ _ _ ltac:(done) ltac:(done) Hv
      with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    iPoseProof (read_local_member a p struct_bytesobject "ob_shash" Ha
      ltac:(by eexists) with "Hbound") as "#Hfield".
    indexed_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    wps_bind. iApply ("Hfield" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hhash"). iIntros "Hhash".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
    rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.

  Definition bytes_end_expr (c a : loc) :=
    (((!{PtrOp} (Val c)) at{struct_bytesobject} "ob_sval")
      at_offset{it_layout u8, PtrOp, IntOp i64} (use{IntOp i64} (Val a)))%E.

  (* The object allocation contains one extra writable byte.
     The payload itself is deliberately left untouched. *)
  Lemma wps_bytes_end c a p n s Q Φ :
    loc_in_bounds p 40 -∗ pointer_word c p -∗ integer_field a i64 (Z.of_nat n) -∗
    bytes_end p n ↦|it_layout u8| -∗
    (pointer_word c p -∗ integer_field a i64 (Z.of_nat n) -∗
      bytes_end p n ↦ [zero_byte] -∗ WPs s {{ Q, Φ }}) -∗
    WPs (bytes_end_expr c a <-{IntOp u8} UnOp (CastOp (IntOp u8)) (IntOp i32) (i2v 0 i32); s)
      {{ Q, Φ }}.
  Proof.
    iIntros "#Hb [%Hc Hc] Ha Hzero Hnext".
    iPoseProof (read_local_member c p struct_bytesobject "ob_sval" Hc
      ltac:(by eexists) with "Hb") as "#Hfield".
    have Heq : ((p at{struct_bytesobject}ₗ "ob_sval") offset{it_layout u8}ₗ Z.of_nat n)
        = bytes_end p n.
    { change (p +ₗ 32 +ₗ (1 * Z.of_nat n) = bytes_end p n). by rewrite Z.mul_1_l. }
    iAssert (loc_in_bounds (bytes_end p n) 0) as "#Hend".
    { iDestruct "Hzero" as (old) "(_ & _ & Hdata)". by iApply heap_mapsto_loc_in_bounds_0. }
    iEval (rewrite -Heq) in "Hend".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 u8) 0); [done|done|]. iNext.
    wps_bind. rewrite /bytes_end_expr. wp_bind.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply wp_right_operand. iApply ("Hfield" with "Hc"). iIntros "Hc".
    iApply (wp_ptr_offset _ _ _ _ _ (Z.of_nat n) with "Hend"); [apply val_to_of_loc|done|]. iNext.
    rewrite Heq. iApply (wps_store _ _ _ (IntOp u8) with "Hzero"); first done.
    iIntros (_) "Hzero". have Hz : [zero_byte] = i2v 0 u8 := terminated_scan [].
    iEval (rewrite -Hz) in "Hzero". by iApply ("Hnext" with "[$Hc] Ha Hzero").
  Qed.
End Fields.
