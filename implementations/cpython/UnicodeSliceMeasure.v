From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell TruthOps UnicodeSliceFrame UnicodeSliceBounds.

Local Open Scope Z_scope.

Definition ul_minimum a b :=
  IfE (IntOp i32) ((ul_at a) >{IntOp i64, IntOp i64, i32} (ul_at b))%E
    (ul_at b) (ul_at a).

Section Bounds.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The implementation stores the clipped upper bound back to
     its parameter slot. A negative upper bound survives unchanged. *)
  Lemma wp_ul_minimum a b j n Φ :
    integer_field a i64 j -∗ integer_field b i64 n -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.min j n)⌝ -∗
      a ↦|it_layout i64| -∗ integer_field b i64 n -∗ Φ v) -∗
    WP ul_minimum a b {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hnext".
    rewrite /ul_minimum. set test := ((ul_at a) >{IntOp i64, IntOp i64, i32} (ul_at b))%E.
    wp_bind. subst test.
    iApply wp_left_operand. iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (w Hw) "Hb".
    iApply (wp_order _ _ _ _ _ true _ Hv Hw). iNext.
    destruct (bool_decide (j > n)) eqn:Hgreater.
    - apply bool_decide_eq_true_1 in Hgreater. rewrite Z.min_r; last lia.
      iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_read_integer with "Hb"). iIntros (r Hr) "Hb".
      iApply ("Hnext" with "[] [Ha] Hb"); first done. by iApply forget_integer.
    - apply bool_decide_eq_false_1 in Hgreater. rewrite Z.min_l; last lia.
      iApply (wp_if_int _ _ _ _ _ 0); first done.
      iApply (wp_read_integer with "Ha"). iIntros (r Hr) "Ha".
      iApply ("Hnext" with "[] [Ha] Hb"); first done. by iApply forget_integer.
  Qed.

  Lemma wps_ul_difference f i j n s Q Φ :
    0 ≤ i ≤ j ->
    ul_fields f i j n -∗
    (ul_fields f i j (j - i) -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val (ul_size f) <-{IntOp i64}
      ((ul_at (ul_high f)) -{IntOp i64, IntOp i64} (ul_at (ul_low f))); s) {{ Q, Φ }}.
  Proof.
    iIntros (Hbounds) "(Hi & Hj & Hn) Hnext". wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hj"). iIntros (v Hv) "Hj".
    iApply wp_right_operand. iApply (wp_read_integer with "Hi"). iIntros (w Hw) "Hi".
    have Hdiff : (j - i) ∈ i64.
    { have H := val_to_Z_in_range _ _ _ Hv. change (-2^63 ≤ j ≤ 2^63-1) in H.
      change (-2^63 ≤ j-i ≤ 2^63-1). lia. }
    iApply (wp_int_arithop _ _ _ _ j i (j - i)); [done|done|done|done|].
    iIntros (d Hd). iNext.
    iDestruct (forget_integer with "Hn") as "Hn".
    iApply (wps_set_integer _ _ _ (j-i) with "Hn"); first by rewrite (val_to_of_Z _ _ _ _ Hd).
    iIntros "Hn". by iApply ("Hnext" with "[$Hi $Hj $Hn]").
  Qed.
End Bounds.
