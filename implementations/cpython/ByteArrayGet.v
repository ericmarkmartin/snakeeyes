From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields ReserveCells Thread Payload UnicodeSized
  ByteArrayViewCode ByteArrayView ByteArrayGetFrame ByteArrayFill.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Get.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (P : iProp Σ).

  (* The NULL-view diagnostic precedes even the first size read. *)
  Theorem wp_bytearray_getbuffer_null api e h v flags Φ :
    int_value v flags -> fntbl_entry api (array_get_body e) -∗
    WP text_set (ba_set e) (ba_error e) (ba_null e) {{ _, Φ (i2v (-1) i32) }} -∗
    WP get_call api (h,NULL_loc,v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hset".
    iApply (wp_array_get_frame _ _ _ _ _ _ _ Hv with "Hapi").
    iIntros (a b c d) "Ha [%Hb Hb] %Hc Hc Hd". bytearray_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    bytearray_jump. wps_bind. iApply (wp_wand with "Hset"). iIntros (u) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc". by iFrame.
  Qed.

  Theorem wp_bytearray_getbuffer api e h p v flags n q k P Φ :
    int_value v flags -> fntbl_entry api (array_get_body e) -∗
    fntbl_entry (ba_start e) (impl_PyByteArray_AS_STRING (ba_empty e) (ba_size e)) -∗
    reads_size P (call_ptr (ba_size e) h) n -∗ loc_in_bounds p 0 -∗
    P -∗ array_route h q n k (ba_empty e) -∗
    (∀ len, ⌜val_to_Z len i64 = Some n⌝ -∗ P -∗ array_route h q n k (ba_empty e) -∗
      WP fill_info_call (ba_fill e) (p,h,k,len,i2v 0 i32,v) {{ array_fill_result h Φ }}) -∗
    WP get_call api (h,p,v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi #Hptr #Hsize #Hp HP Hroute Hnext".
    iApply (wp_array_get_frame _ _ _ _ _ _ _ Hv with "Hapi").
    iIntros (a b c d) "[%Ha Ha] [%Hb Hb] %Hc Hc Hd". bytearray_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    bytearray_jump. bytearray_jump. wps_bind. iApply wp_operand.
    iPoseProof (read_PyByteArray_AS_STRING _ _ _ _ q _ k with "Hptr Hsize") as "#Hget".
    iPoseProof (read_bytearray_call _ _ _ _ _ Ha with "Hget") as "#Hread".
    iApply ("Hread" with "[$Ha $HP $Hroute]"). iIntros "(Ha & HP & Hroute)".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. iApply wp_left_operand.
    iApply (wp_array_fill _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hv
      with "Hsize HP [$Ha] [$Hb] Hc [$Hd]"); try done.
    iIntros (len Hlen) "HP Ha Hb Hc Hd".
    iApply (wp_wand with "(Hnext [//] HP Hroute)"). iIntros (r) "Hout".
    by iApply (wp_array_fill_result e with "Ha Hb Hc Hd Hout").
  Qed.
End Get.
