From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeNewFrame TruthOps.

Local Open Scope Z_scope.

Section Threshold.
  Context `{!refinedcG Σ}.

  Lemma wps_below_literal k it m threshold join yes no Q Φ :
    val_to_Z (i2v threshold i32) i32 = Some threshold -> threshold ∈ it ->
    integer_field k it m -∗
    (integer_field k it m -∗ WPs (if decide (m < threshold) then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: BinOp (LtOp i32) (IntOp it) (IntOp it)
      (use{IntOp it} (Val k)) (UnOp (CastOp (IntOp it)) (IntOp i32) (i2v threshold i32))
      then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hthreshold Hrange) "Hk Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hk"). iIntros (x Hx) "Hk". iApply wp_right_operand.
    iApply (wp_integer_cast _ _ _ _ _ Hthreshold Hrange). iIntros (v Hv).
    iApply (wp_int_lt _ _ _ m threshold); [done|done|]. iNext.
    destruct (decide (m < threshold)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply "Hnext".
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply "Hnext".
  Qed.

  (* The kind tag is also the code unit size in bytes. The source
     materializes both an int and a signed Py_ssize_t. *)
  Lemma wps_set_width f k s Q Φ :
    val_to_Z (i2v k i32) i32 = Some k -> k ∈ i64 ->
    nu_kind f ↦|it_layout i32| -∗ nu_width f ↦|it_layout i64| -∗
    (integer_field (nu_kind f) i32 k -∗ integer_field (nu_width f) i64 k -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val (nu_kind f) <-{IntOp i32} i2v k i32;
      Val (nu_width f) <-{IntOp i64} UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v k i32);
      s) {{ Q, Φ }}.
  Proof.
    iIntros (Hk Hrange) "Hk Hw Hnext".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wps_set_cast _ _ _ _ _ _ _ Hk Hrange with "Hw"). by iApply "Hnext".
  Qed.
End Threshold.
