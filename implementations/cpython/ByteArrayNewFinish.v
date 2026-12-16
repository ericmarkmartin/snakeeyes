From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields ReserveFields ReserveCells IntegerCell UCS4Widen
  StoreMember InitFrame InitVar ByteArrayNewCode ByteArrayNewFrame ByteArrayNewStorage.
Require SnakeEyes.CPython.InitCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition array_set_size e :=
    fntbl_entry (InitFrame.set_size (an_init e)) InitCode.impl_Py_SET_SIZE.

  Lemma read_array_base d p base :
    loc_in_bounds p 56 -∗
    reads_ptr (pointer_word d p ∗ pointer_word (p +ₗ 32) base)
      (use{PtrOp} ((!{PtrOp} (Val d)) at{struct_bytearrayobject} "ob_bytes"))%E base.
  Proof.
    iIntros "#Hb". iApply read_word.
    iApply (read_embedded _ _ p struct_bytearrayobject "ob_bytes" with "Hb");
      [by eexists|iApply read_cursor].
  Qed.

  (* The type header is already initialized by _PyObject_New. The
     constructor still writes the size, capacity, logical starting
     address and export counter, in this order. *)
  Lemma wps_finish_array e a b c d src n alloc p base Φ :
    array_set_size e -∗ loc_in_bounds p 56 -∗
    pointer_word a src -∗ integer_field b i64 n -∗
    integer_field c i64 alloc -∗ pointer_word d p -∗
    array_remaining p -∗ pointer_word (p +ₗ 32) base -∗
    (array_record p n alloc base -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#4" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros "#Hset #Hbound Ha Hb Hc Hd (Hsize & Halloc & Hstart & Hexports) Hdata Hnext".
    iPoseProof (read_cast with "[]") as "#Hcast"; first iApply (read_cursor d p).
    array_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "Hd"). iIntros "Hd".
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iPoseProof (wp_Py_SET_SIZE _ _ _ _ Hv with "Hset Hsize") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "Hsize".
    iApply wps_exprs. iApply step_fupd_intro => //. iNext.
    wps_bind. iApply (wp_read_integer with "Hc"). iIntros (w Hw) "Hc".
    iApply (wps_integer_member struct_bytearrayobject "ob_alloc" _ _ _ _ _ p _ _ _ _
      ltac:(by eexists) ltac:(done) Hw with "[] Hbound Hd Halloc"); first iApply read_cursor.
    iIntros "Hd Halloc". wps_bind.
    iPoseProof (read_array_base d p base with "Hbound") as "#Hbase".
    iApply ("Hbase" with "[$Hd $Hdata]"). iIntros "[Hd Hdata]".
    iApply (wps_store_member struct_bytearrayobject "ob_start" _ PtrOp _ _ p
      with "[] Hbound Hd Hstart"); [by eexists|done|apply val_of_loc_n_length|iApply read_cursor|].
    iIntros (Hs) "Hd Hstart". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_integer_member struct_bytearrayobject "ob_exports" _ _ 0 _ _ p
      with "[] Hbound Hd Hexports"); [by eexists|done|done|iApply read_cursor|].
    iIntros "Hd Hexports". wps_bind. iApply ("Hcast" with "Hd"). iIntros "Hd". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hd") as "Hd".
    iPoseProof (forget_integer with "Hb") as "Hb". iPoseProof (forget_integer with "Hc") as "Hc".
    iFrame "Ha Hb Hc Hd". iApply "Hnext". by iFrame "Hsize Halloc Hdata Hstart Hbound Hexports".
  Qed.

  Lemma wps_empty_array e a b c d src p Φ :
    array_set_size e -∗ pointer_word a src -∗ integer_field b i64 0 -∗
    c ↦|it_layout i64| -∗ pointer_word d p -∗ array_blank p -∗
    (array_record p 0 0 NULL_loc -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#5" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros "#Hset Ha Hb Hc Hd (#Hbound & Hremaining & Hdata) Hnext".
    array_new_jump. iApply (wps_store_member struct_bytearrayobject "ob_bytes" _ PtrOp _ _ p
      with "[] Hbound Hd Hdata"); [by eexists|done|apply val_of_loc_n_length|iApply read_cursor|].
    iIntros (Hs) "Hd Hdata". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_set_integer _ _ _ 0 with "Hc"); first done. iIntros "Hc".
    by iApply (wps_finish_array with "Hset Hbound Ha Hb Hc Hd Hremaining [$Hdata] Hnext").
  Qed.
End Finish.
