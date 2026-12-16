From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell WideCharFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition wc_loop (byte : bool) := if byte then "#3" else "#10".
Definition wc_dec (byte : bool) := if byte then "#4" else "#11".
Definition wc_exit (byte : bool) := if byte then "#5" else "#12".
Definition wc_write (byte : bool) := if byte then "#6" else "#13".
Definition wc_break (byte : bool) := if byte then "#7" else "#14".
Definition wc_more (byte : bool) := if byte then "#8" else "#15".
Definition wc_continue (byte : bool) := if byte then "__cerb_continue0" else "__cerb_continue1".

Definition wc_guard f byte :=
  (Val (wf_saved f byte) <-{IntOp i64} use{IntOp i64} (Val (wf_n f));
   Val (wf_n f) <-{IntOp i64}
    (use{IntOp i64} (Val (wf_n f))) -{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32));
   if{IntOp i32, Some (wc_write byte)}:
    BinOp (EqOp i32) (IntOp i64) (IntOp i64)
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32)) (use{IntOp i64} (Val (wf_saved f byte)))
   then Goto (wc_break byte) else Goto (wc_more byte))%E.

Lemma wc_guard_lookup e f byte :
  wide_blocks e f !! wc_dec byte = Some (wc_guard f byte).
Proof. by destruct byte. Qed.

Section Guard.
  Context `{!refinedcG Σ}.

  (* size-- tests the old value. The last iteration decrements zero to
     minus one and exits without accessing either data buffer. *)
  Lemma wps_wc_guard e f byte n Φ :
    0 ≤ n -> integer_field (wf_n f) i64 n -∗ wf_saved f byte ↦|it_layout i64| -∗
    (integer_field (wf_n f) i64 (n - 1) -∗ wf_saved f byte ↦|it_layout i64| -∗
      WPs Goto (if decide (n = 0) then wc_exit byte else wc_write byte)
        {{ wide_blocks e f, wide_post f Φ }}) -∗
    WPs Goto (wc_loop byte) {{ wide_blocks e f, wide_post f Φ }}.
  Proof.
    iIntros (Hpos) "Hn Hs Hnext".
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 1 i32
      then Goto (wc_dec byte) else Goto (wc_exit byte))%E); first by destruct byte.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply (wps_goto _ _ _ _ (wc_guard_lookup e f byte)). iNext. rewrite /wc_guard.
    wps_bind. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hs"). iIntros "Hs".
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (u Hu) "Hn". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    have Hdec : n - 1 ∈ i64.
    { have Hn := val_to_Z_in_range _ _ _ Hv. change (-2^63 ≤ n ≤ 2^63-1) in Hn.
      change (-2^63 ≤ n - 1 ≤ 2^63-1). lia. }
    iApply (wp_int_arithop _ _ _ _ n 1 (n-1)); [done|done|done|done|]. iIntros (r Hr). iNext.
    iDestruct (forget_integer with "Hn") as "Hn".
    iApply (wps_set_integer _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr) with "Hn"). iIntros "Hn".
    wps_bind. iApply wp_left_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|].
    iNext. iApply wp_right_operand. iApply (wp_read_integer with "Hs"). iIntros (x Hx) "Hs".
    iDestruct (forget_integer with "Hs") as "Hs".
    iApply (wp_int_eq _ _ _ 0 n); [done|done|]. iNext.
    destruct (decide (n = 0)) as [->|Hnonzero].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ (Goto (wc_exit byte))); first by destruct byte.
      iNext. by iApply ("Hnext" with "Hn Hs").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto (wc_write byte))); first by destruct byte.
      iNext. by iApply ("Hnext" with "Hn Hs").
  Qed.
End Guard.
