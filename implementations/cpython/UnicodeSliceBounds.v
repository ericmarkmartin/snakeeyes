From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import Probe IndexBounds TruthOps IntegerCell UnicodeSliceFrame.

Local Open Scope Z_scope.

Definition ul_at (a : loc) := (use{IntOp i64} (Val a))%E.
Definition ul_zero := UnOp (CastOp (IntOp i64)) (IntOp i32) (Val (i2v 0 i32)).

Definition ul_whole (i j n : Z) := bool_decide (i = 0) && bool_decide (j = n).
Definition ul_negative (i j : Z) := bool_decide (i < 0) || bool_decide (j < 0).
Definition ul_outside (i j n : Z) := bool_decide (i >= n) || bool_decide (j < i).

Definition ul_equal := BinOp (EqOp i32) (IntOp i64) (IntOp i64).
Definition ul_whole_test f :=
  ((ul_equal (ul_at (ul_low f)) ul_zero) &&{IntOp i32, IntOp i32, i32}
    (ul_equal (ul_at (ul_high f)) (ul_at (ul_size f))))%E.

Definition ul_negative_test f :=
  (((ul_at (ul_low f)) <{IntOp i64, IntOp i64, i32} ul_zero) ||{IntOp i32, IntOp i32, i32}
    ((ul_at (ul_high f)) <{IntOp i64, IntOp i64, i32} ul_zero))%E.

Definition ul_outside_test f :=
  (((ul_at (ul_low f)) ≥{IntOp i64, IntOp i64, i32} (ul_at (ul_size f))) ||{IntOp i32, IntOp i32, i32}
    ((ul_at (ul_high f)) <{IntOp i64, IntOp i64, i32} (ul_at (ul_low f))))%E.

Section Bounds.
  Context `{!refinedcG Σ}.

  Lemma read_ul_whole f i j n :
    ⊢ reads_flag (ul_fields f i j n) (ul_whole_test f) (ul_whole i j n).
  Proof.
    iApply flag_and.
    - iIntros "!>" (Φ) "(Hi & Hj & Hn) Hnext".
      iApply wp_left_operand. iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ _ 0 _ Hv); first done. iNext.
      iApply ("Hnext" with "[] [$Hi $Hj $Hn]"). by rewrite i2v_bool_Some.
    - iIntros "!> _ !>" (Φ) "(Hi & Hj & Hn) Hnext".
      iApply wp_left_operand. iApply (wp_read_integer with "Hj"). iIntros (v Hv) "Hj".
      iApply wp_right_operand. iApply (wp_read_integer with "Hn"). iIntros (w Hw) "Hn".
      iApply (wp_int_eq _ _ _ _ _ _ Hv Hw). iNext.
      iApply ("Hnext" with "[] [$Hi $Hj $Hn]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_ul_negative f i j n :
    ⊢ reads_flag (ul_fields f i j n) (ul_negative_test f) (ul_negative i j).
  Proof.
    iApply flag_or.
    - iIntros "!>" (Φ) "((%Ha & %v & %Hv & Hi) & Hj & Hn) Hnext".
      iApply (read_negative_index _ _ _ Ha Hv with "Hi"). iIntros (w Hw) "Hi".
      iApply ("Hnext" with "[] [Hi $Hj $Hn]"); first done.
      iSplit; first done. iExists v. by iFrame.
    - iIntros "!>" (Φ) "(Hi & (%Ha & %v & %Hv & Hj) & Hn) Hnext".
      iApply (read_negative_index _ _ _ Ha Hv with "Hj"). iIntros (w Hw) "Hj".
      iApply ("Hnext" with "[] [$Hi Hj $Hn]"); first done.
      iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma read_ul_outside f i j n :
    ⊢ reads_flag (ul_fields f i j n) (ul_outside_test f) (ul_outside i j n).
  Proof.
    iApply flag_or.
    - iIntros "!>" (Φ) "(Hi & Hj & Hn) Hnext".
      iApply wp_left_operand. iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi".
      iApply wp_right_operand. iApply (wp_read_integer with "Hn"). iIntros (w Hw) "Hn".
      iApply (wp_int_ge _ _ _ _ _ _ Hv Hw). iNext.
      iApply ("Hnext" with "[] [$Hi $Hj $Hn]"). by rewrite i2v_bool_Some.
    - iIntros "!>" (Φ) "(Hi & Hj & Hn) Hnext".
      iApply wp_left_operand. iApply (wp_read_integer with "Hj"). iIntros (v Hv) "Hj".
      iApply wp_right_operand. iApply (wp_read_integer with "Hi"). iIntros (w Hw) "Hi".
      iApply (wp_order _ _ _ _ _ false _ Hv Hw). iNext.
      iApply ("Hnext" with "[] [$Hi $Hj $Hn]"). by rewrite i2v_bool_Some.
  Qed.
End Bounds.
