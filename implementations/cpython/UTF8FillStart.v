From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen UCS4Input UCS4Span UnicodeUnit
  UTF8FillCode UTF8FillFrame UTF8FillBuffer.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition writer_view e (wr : loc) :=
  (IfE (IntOp i32)
    (use{IntOp i32} ((Val wr) at{struct_bytes_writer} "use_small_buffer"))
    (&((Val wr) at{struct_bytes_writer} "small_buffer"))
    (Call (Val (fe_bytes e)) [UnOp (CastOp PtrOp) PtrOp
      (use{PtrOp} ((Val wr) at{struct_bytes_writer} "buffer"))]))%E.

Section Start.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Local Lemma wp_writer_bytes_start e wr owner Φ :
    fntbl_entry (fe_bytes e) impl_PyBytes_AS_STRING -∗
    loc_in_bounds wr 552 -∗ loc_in_bounds owner 40 -∗ pointer_word wr owner -∗
    (pointer_word wr owner -∗ Φ (val_of_loc (owner +ₗ 32))) -∗
    WP (Call (Val (fe_bytes e)) [UnOp (CastOp PtrOp) PtrOp
      (use{PtrOp} ((Val wr) at{struct_bytes_writer} "buffer"))])%E {{ Φ }}.
  Proof.
    iIntros "Hbytes #Hb #Hbound Hptr Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    wp_bind. iApply (wp_get_member _ _ _ struct_bytes_writer "buffer" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext.
    rewrite (proj1 (writer_offsets wr owner)).
    iApply (read_cursor with "Hptr"). iIntros "Hptr".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyBytes_AS_STRING with "Hbytes Hbound") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "->". by iApply "Hnext".
  Qed.

  Lemma wp_writer_view e wr path Φ :
    fntbl_entry (fe_bytes e) impl_PyBytes_AS_STRING -∗ writer_fields wr path -∗
    (writer_fields wr path -∗ Φ (val_of_loc (writer_start wr path))) -∗
    WP writer_view e wr {{ Φ }}.
  Proof.
    iIntros "Hbytes (#Hb & Hsmall & Howner) Hnext". rewrite /writer_view /AddrOf.
    wp_bind. iApply (wp_get_member _ _ _ struct_bytes_writer "use_small_buffer" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext. wp_bind.
    iApply (wp_read_integer with "Hsmall"). iIntros (v Hv) "Hsmall".
    iApply (wp_if_int _ _ _ _ _ _ Hv). destruct path as [|owner|owner t].
    { iApply (wp_get_member _ _ _ struct_bytes_writer "small_buffer" with "Hb");
        [apply val_to_of_loc|by eexists|]. iNext.
      iApply "Hnext". rewrite /writer_fields. by iFrame "∗ Hb". }
    all: iDestruct "Howner" as "(Hptr & #Hbound & Htype)";
      iApply (wp_writer_bytes_start with "Hbytes Hb Hbound Hptr"); iIntros "Hptr";
      iApply "Hnext"; rewrite /writer_fields /writer_owner; by iFrame "∗ Hb Hbound".
  Qed.

  Lemma wp_writer_length a b wr path bytes Φ :
    Z.of_nat (length bytes) < max_int i64 ->
    pointer_word a (writer_end wr path bytes) -∗ pointer_word b (writer_start wr path) -∗
    writer_payload wr path bytes -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (length bytes))⌝ -∗
      pointer_word a (writer_end wr path bytes) -∗ pointer_word b (writer_start wr path) -∗
      writer_payload wr path bytes -∗ Φ v) -∗
    WP (UnOp (CastOp (IntOp i64)) (IntOp ptrdiff_t)
      ((use{PtrOp} (Val a)) sub_ptr{it_layout u8, PtrOp, PtrOp} (use{PtrOp} (Val b))))%E {{ Φ }}.
  Proof.
    iIntros (Hn) "Ha Hb Hdata Hnext".
    iDestruct (writer_payload_bounds with "Hdata") as "[#Hstart #Hend]".
    have Hsize : Z.of_nat (length bytes) ∈ i64.
    { change (Z.of_nat (length bytes) < 9223372036854775807) in Hn.
      change (-9223372036854775808 ≤ Z.of_nat (length bytes) ≤ 9223372036854775807). lia. }
    have Heq : source_at (writer_start wr path) ByteWidth (length bytes) = writer_end wr path bytes.
    { rewrite /source_at unit_offset /writer_end /unit_kind Z.mul_1_l. done. }
    rewrite -Heq.
    iApply (wp_unit_distance_at b a ByteWidth _ _ _ _ Hsize with "Hstart Hend Hb Ha Hdata").
    - rewrite Heq. iApply writer_payload_alive.
    - iIntros (v Hv) "Hb Ha Hdata". by iApply ("Hnext" with "[] Ha Hb Hdata").
  Qed.
End Start.
