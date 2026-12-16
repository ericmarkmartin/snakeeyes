From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell GCMalloc Latin1Frame
  UTF8FillFrame UTF8FillEncode UnicodeUnit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition latin_limit := max_int i64 / 2.
Definition latin_reservation (data : list byte) := (2 * length data)%nat.

Lemma latin_limit_value : latin_limit = 4611686018427387903.
Proof. done. Qed.

Lemma latin_reservation_value data :
  Z.of_nat (latin_reservation data) = Z.of_nat (length data) * 2.
Proof. rewrite /latin_reservation Nat2Z.inj_mul. lia. Qed.

Section Size.
  Context `{!refinedcG Σ}.

  Lemma wps_latin_limit e w f n Φ :
    integer_field (lf_size f) i64 n -∗ lf_max f ↦|it_layout i64| -∗
    (integer_field (lf_size f) i64 n -∗ integer_field (lf_max f) i64 2 -∗
      WPs Goto (if bool_decide (n > latin_limit) then "#11" else "#12")
        {{ latin_blocks e w f, Φ }}) -∗
    WPs Goto "#0" {{ latin_blocks e w f, Φ }}.
  Proof.
    iIntros "Hn Hmax Hnext". latin_jump.
    iApply (wps_set_cast _ _ _ 2 with "Hmax"); [done|done|]. iIntros "Hmax".
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply wp_right_operand.
    iApply (wp_read_integer with "Hmax"). iIntros (u Hu) "Hmax".
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 2 latin_limit); [done|done|done|done|].
    iIntros (x Hx). iNext. iApply (wp_int_gt _ _ _ _ _ _ Hv (val_to_of_Z _ _ _ _ Hx)). iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (n > latin_limit)))); first by apply i2v_bool_Some.
    destruct (bool_decide (n > latin_limit)); by iApply ("Hnext" with "Hn Hmax").
  Qed.

  Lemma wp_latin_reservation f data (Φ : val -> iProp Σ) :
    Z.of_nat (length data) ≤ latin_limit ->
    integer_field (lf_size f) i64 (Z.of_nat (length data)) -∗ integer_field (lf_max f) i64 2 -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (latin_reservation data))⌝ -∗
      integer_field (lf_size f) i64 (Z.of_nat (length data)) -∗ lf_max f ↦|it_layout i64| -∗ Φ v) -∗
    WP ((use{IntOp i64} (Val (lf_size f))) ×{IntOp i64, IntOp i64}
        (use{IntOp i64} (Val (lf_max f))))%E {{ Φ }}.
  Proof.
    iIntros (Hlimit) "Hn Hmax Hnext".
    iApply wp_left_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (wp_read_integer with "Hmax"). iIntros (u Hu) "Hmax".
    have Hsize : Z.of_nat (length data) * 2 ∈ i64.
    { rewrite latin_limit_value in Hlimit.
      change (-9223372036854775808 ≤ Z.of_nat (length data) * 2 ≤ 9223372036854775807). lia. }
    iApply (wp_int_arithop _ _ _ _ (Z.of_nat (length data)) 2 (Z.of_nat (length data) * 2));
      [done|done|done|done|].
    iIntros (r Hr). iNext. iPoseProof (forget_integer with "Hmax") as "Hmax".
    iApply ("Hnext" with "[] Hn Hmax"). iPureIntro. rewrite latin_reservation_value.
    by eapply val_to_of_Z.
  Qed.

  (* This is a theorem about the encoder alone. The caller would
     still have to justify deallocating an uninitialized writer. *)
  Theorem wp_ucs1lib_utf8_overflow e w wr h d nv n (R : iProp Σ) :
    val_to_Z nv i64 = Some n -> n > latin_limit ->
    fntbl_entry (fe_encode1 e) (latin_body e w) -∗ writer_slot wr -∗
    WP Call (Val (fe_nomem e)) [] {{ _, R }} -∗
    WP encode_to e ByteWidth wr h d nv {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ writer_slot wr ∗ R }}.
  Proof.
    iIntros (Hv Hlarge) "Hfn Hslot Hnomem". iApply (wp_latin_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f) "Hwr Hd Hn Hmax Hscratch".
    iApply (wps_latin_limit with "Hn Hmax"). iIntros "Hn Hmax".
    rewrite bool_decide_true; last done. latin_jump. wps_bind.
    iApply (wp_wand with "Hnomem"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_word with "Hwr") as "Hwr".
    iPoseProof (forget_word with "Hd") as "Hd".
    iPoseProof (forget_integer with "Hn") as "Hn".
    iPoseProof (forget_integer with "Hmax") as "Hmax". rewrite /latin_post. by iFrame.
  Qed.
End Size.
