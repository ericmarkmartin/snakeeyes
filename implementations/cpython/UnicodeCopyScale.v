From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell TruthOps Fields UCS4Widen.

Local Open Scope Z_scope.

Definition cc_scaled (k n : loc) :=
  ((UnOp (CastOp (IntOp i64)) (IntOp i32) (use{IntOp i32} (Val k))) ×{IntOp i64, IntOp i64}
    (use{IntOp i64} (Val n)))%E.

Definition cc_offset (d k i : loc) :=
  ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val d)))
    at_offset{it_layout u8, PtrOp, IntOp i64} (cc_scaled k i))%E.

Definition cc_amount k n := UnOp (CastOp (IntOp u64)) (IntOp i64) (cc_scaled k n).

Section Scale.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_cc_scaled k m width n Φ :
    width * n ∈ i64 ->
    integer_field k i32 width -∗ integer_field m i64 n -∗
    (∀ v, ⌜val_to_Z v i64 = Some (width * n)%Z⌝ -∗
      integer_field k i32 width -∗ integer_field m i64 n -∗ Φ v) -∗
    WP cc_scaled k m {{ Φ }}.
  Proof.
    iIntros (Hfit) "Hk Hm Hnext". rewrite /cc_scaled.
    iApply wp_left_operand. iApply wp_operand.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iApply (wp_integer_cast _ _ _ _ _ Hv).
    { have H := val_to_Z_in_range _ _ _ Hv. change (-2^31 ≤ width ≤ 2^31-1) in H.
      change (-2^63 ≤ width ≤ 2^63-1). lia. }
    iIntros (w Hw). iApply wp_right_operand.
    iApply (wp_read_integer with "Hm"). iIntros (u Hu) "Hm".
    iApply (wp_int_arithop _ _ _ _ width n (width * n)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] Hk Hm"). by rewrite (val_to_of_Z _ _ _ _ Hr).
  Qed.

  Lemma wp_cc_offset d k m data width i Φ :
    width * i ∈ i64 -> loc_in_bounds (data +ₗ (width * i)%Z) 0 -∗
    pointer_word d data -∗ integer_field k i32 width -∗ integer_field m i64 i -∗
    (pointer_word d data -∗ integer_field k i32 width -∗ integer_field m i64 i -∗
      Φ (val_of_loc (data +ₗ (width * i)%Z))) -∗
    WP cc_offset d k m {{ Φ }}.
  Proof.
    iIntros (Hfit) "#Hb Hd Hk Hm Hnext". rewrite /cc_offset.
    iPoseProof (read_cursor d data) as "#Hcursor".
    iPoseProof (read_cast with "Hcursor") as "#Hread".
    iApply wp_left_operand. iApply (wp_cc_scaled _ _ _ _ _ Hfit with "Hk Hm").
    iIntros (v Hv) "Hk Hm". iApply wp_right_operand.
    iApply ("Hread" with "Hd"). iIntros "Hd".
    iApply (wp_ptr_offset _ _ data _ _ (width * i)); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_sz1. }
    iNext. rewrite offset_loc_sz1; last done. by iApply ("Hnext" with "Hd Hk Hm").
  Qed.

  Lemma wp_cc_amount k m width n Φ :
    width * n ∈ i64 -> width * n ∈ u64 ->
    integer_field k i32 width -∗ integer_field m i64 n -∗
    (∀ v, ⌜val_to_Z v u64 = Some (width * n)%Z⌝ -∗
      integer_field k i32 width -∗ integer_field m i64 n -∗ Φ v) -∗
    WP cc_amount k m {{ Φ }}.
  Proof.
    iIntros (Hfit Hu) "Hk Hm Hnext". iApply wp_operand.
    iApply (wp_cc_scaled _ _ _ _ _ Hfit with "Hk Hm"). iIntros (v Hv) "Hk Hm".
    iApply (wp_integer_cast _ _ _ _ _ Hv Hu). iIntros (w Hw).
    by iApply ("Hnext" with "[] Hk Hm").
  Qed.
End Scale.
