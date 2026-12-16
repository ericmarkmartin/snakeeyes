From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  BufferStorage MemCopyModel BytesNewRow BytesStringCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition string_count (b : loc) :=
  (use{IntOp u64} (Val b) +{IntOp u64, IntOp u64}
    UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32))%E.

Definition string_copy (copy a b c : loc) :=
  Call (Val copy) [((!{PtrOp} (Val c)) at{struct_bytesobject} "ob_sval")%E;
    (use{PtrOp} (Val a))%E; string_count b].

Lemma terminated_length bs : length (terminated bs) = (length bs + 1)%nat.
Proof. by rewrite /terminated length_fmap length_app. Qed.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma bytes_string_room p bs :
    byte_block (p +ₗ 32) (length bs) -∗ bytes_end p (length bs) ↦|it_layout u8| -∗
    byte_block (p +ₗ 32) (length (terminated bs)).
  Proof.
    rewrite terminated_length (split_block _ (length bs + 1)%nat (length bs)); last lia.
    rewrite /bytes_end block_layout. iIntros "$ [_ Hlast]".
    by replace (length bs + 1 - length bs)%nat with 1%nat by lia.
  Qed.

  Lemma wp_string_count b n Φ :
    Z.of_nat n ≤ bytes_limit -> integer_field b u64 (Z.of_nat n) -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat n + 1)%Z⌝ -∗ integer_field b u64 (Z.of_nat n) -∗ Φ v) -∗
    WP string_count b {{ Φ }}.
  Proof.
    iIntros (Hlimit) "Hb Hnext". rewrite /string_count. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    have Hfit : Z.of_nat n + 1 ∈ u64.
    { change (Z.of_nat n ≤ 9223372036854775807 - 33) in Hlimit.
      change (0 ≤ Z.of_nat n + 1 ≤ 2^64-1). lia. }
    iApply (wp_int_arithop _ _ _ _ (Z.of_nat n) 1 (Z.of_nat n + 1)); [done|done|done|done|].
    iIntros (u Hu). iNext. iApply ("Hnext" with "[] Hb"). by rewrite (val_to_of_Z _ _ _ _ Hu).
  Qed.

  (* The length here includes the terminator. A single memcpy
     initializes the payload and its extra byte at offset 32+n. *)
  Lemma wp_string_copy copy a b c src q bs p Φ :
    Z.of_nat (length bs) ≤ bytes_limit ->
    fntbl_entry copy memcpy_body -∗ loc_in_bounds p 40 -∗ pointer_word a src -∗
    integer_field b u64 (Z.of_nat (length bs)) -∗ pointer_word c p -∗
    src ↦{q} terminated bs -∗ byte_block (p +ₗ 32) (length bs) -∗
    bytes_end p (length bs) ↦|it_layout u8| -∗
    (∀ r, pointer_word a src -∗ integer_field b u64 (Z.of_nat (length bs)) -∗
      pointer_word c p -∗ src ↦{q} terminated bs -∗ (p +ₗ 32) ↦ terminated bs -∗ Φ r) -∗
    WP string_copy copy a b c {{ Φ }}.
  Proof.
    iIntros (Hlimit) "Hcopy #Hbound Ha Hb [%Hc Hc] Hsrc Hroom Hlast Hnext".
    iDestruct (bytes_string_room with "Hroom Hlast") as (raw Hlen) "Hdst".
    iPoseProof (read_local_member c p struct_bytesobject "ob_sval" Hc
      ltac:(by eexists) with "Hbound") as "#Hfield".
    rewrite /string_copy. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hfield" with "Hc"). iIntros "Hc".
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_string_count _ _ _ Hlimit with "Hb"). iIntros (u Hu) "Hb".
    have Hcount : val_to_Z u u64 = Some (Z.of_nat (length (terminated bs)))
      by rewrite terminated_length Nat2Z.inj_add.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hlen Hcount with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Hdst & Hsrc)".
    by iApply ("Hnext" with "Ha Hb [$Hc] Hsrc Hdst").
  Qed.
End Copy.
