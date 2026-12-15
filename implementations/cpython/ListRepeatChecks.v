From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe MemoryLimit Payload ListCells ListRepeatSlot IndexedFrame ListRepeatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition repeat_compare (a : loc) n :=
  BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val a))%E
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (Val (i2v n i32))).

Definition repeat_unchanged a b :=
  LogicalOr (IntOp i32) (IntOp i32) i32 (repeat_compare a 0) (repeat_compare b 1).

Definition repeat_too_large (a b : loc) :=
  BinOp (GtOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val a))%E
    (BinOp DivOp (IntOp i64) (IntOp i64) (Val (i2v (max_int i64) i64)) (use{IntOp i64} (Val b))%E).

Section Checks.
  Context `{!refinedcG Σ}.

  Local Lemma read_repeat_equal a n k :
    k = 0 ∨ k = 1 ->
    ⊢ reads_flag (number a n) (repeat_compare a k) (bool_decide (n = k)).
  Proof.
    intros Hk. iIntros "!>" (Φ) "Ha Hnext".
    iDestruct "Ha" as (v [Ha Hv]) "Ha".
    rewrite /repeat_compare. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v k i64) k);
      [by destruct Hk as [-> | ->]|by destruct Hk as [-> | ->]|]. iNext.
    iApply (wp_int_eq _ _ _ n k); [done|by destruct Hk as [-> | ->]|]. iNext.
    iApply ("Hnext" with "[] [Ha]"); first by iPureIntro; apply i2v_bool_Some.
    iExists v. by iFrame.
  Qed.

  Lemma read_repeat_unchanged a b n k :
    ⊢ reads_flag (number a n ∗ number b k) (repeat_unchanged a b)
      (bool_decide (n = 0 ∨ k = 1)).
  Proof.
    rewrite /repeat_unchanged bool_decide_or. iApply flag_or.
    - iApply (flag_access _ (number a n) with "[] []").
      + iIntros "!> [$ Hb] Ha". by iFrame.
      + iApply read_repeat_equal. by left.
    - iApply (flag_access _ (number b k) with "[] []").
      + iIntros "!> [Ha $] Hb". by iFrame.
      + iApply read_repeat_equal. by right.
  Qed.

  (* The division occurs only when k > 1. Its signed quotient always
     fits in Py_ssize_t, even if the mathematical product would not. *)
  Lemma wp_repeat_limit a b n k (Φ : val -> iProp Σ) :
    1 < k -> number a n -∗ number b k -∗
    (number a n -∗ number b k -∗
      Φ (i2v (bool_to_Z (bool_decide (n*k > max_int i64))) i32)) -∗
    WP repeat_too_large a b {{ Φ }}.
  Proof.
    iIntros (Hk) "Ha Hb Hnext".
    iDestruct "Ha" as (u [Ha Hu]) "Ha". iDestruct "Hb" as (v [Hb Hv]) "Hb".
    have Hrange : (max_int i64 `quot` k) ∈ i64.
    { rewrite Z.quot_div_nonneg; [|done|lia].
      change (-9223372036854775808 ≤ 9223372036854775807 `div` k ≤ 9223372036854775807).
      split; [eapply Z.le_trans; [|apply Z.div_pos; lia]|apply Z.div_le_upper_bound]; lia. }
    rewrite /repeat_too_large. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hu with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_int_arithop _ _ _ _ (max_int i64) k (max_int i64 `quot` k)); [done|done|done| |].
    { split; [lia|done]. }
    iIntros (q Hq). iNext.
    iApply (GCMalloc.wp_int_gt _ _ _ n (max_int i64 `quot` k)); [done|by eapply val_to_of_Z|]. iNext.
    rewrite (bool_decide_ext _ _ (proj2 (quotient_limit n k ltac:(lia)))).
    iApply ("Hnext" with "[Ha] [Hb]"); [iExists u|iExists v]; by iFrame.
  Qed.
End Checks.
