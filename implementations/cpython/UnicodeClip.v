From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import TruthOps IntegerCell ReserveCells Payload UnicodeJoinProbe UnicodeAdjust.

Local Open Scope Z_scope.

Definition ua_check api a (k : loc) join high other :=
  (if{IntOp i32, join}: (use{IntOp i64} (Val k)) >{IntOp i64, IntOp i64, i32} (size_call_expr api a)
    then Goto high else Goto other)%E.

Definition ua_high api a (k : loc) target :=
  (Val k <-{IntOp i64} size_call_expr api a; Goto target)%E.

Section Clip.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* The upper bound also has a positive out-of-range case. The
     lower bound intentionally has no such case. *)
  Lemma wps_ua_clip api a p k P n j join high other add pos clamp keep target Q Φ :
    0 ≤ n ->
    Q !! high = Some (ua_high api a k target) ->
    Q !! other = Some (ua_negative k None add pos) ->
    Q !! add = Some (ua_relative api a k clamp keep) ->
    Q !! pos = Some (Goto target) -> Q !! clamp = Some (ua_reset k target) ->
    Q !! keep = Some (Goto target) ->
    reads_size P (call_ptr api p) n -∗ pointer_word a p -∗ P -∗ integer_field k i64 j -∗
    (pointer_word a p -∗ P -∗ integer_field k i64 (Z.min n (adjust_bound n j)) -∗
      WPs Goto target {{ Q, Φ }}) -∗ WPs ua_check api a k join high other {{ Q, Φ }}.
  Proof.
    iIntros (Hn Hhigh Hother Hadd Hpos Hclamp Hkeep) "#Hlen Ha HP Hk Hnext".
    rewrite /ua_check. wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iPoseProof (read_uj_value _ _ a with "Hlen") as "#Hget".
    iApply wp_right_operand. iApply ("Hget" with "[$Ha $HP]"). iIntros (w Hw) "[Ha HP]".
    iApply (wp_order _ _ _ _ _ true _ Hv Hw). iNext.
    destruct (bool_decide (j > n)) eqn:Hgt.
    - apply bool_decide_eq_true_1 in Hgt.
      rewrite Z.min_l; last by rewrite /adjust_bound; destruct (Z.ltb_spec j 0); lia.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. iApply (wps_goto _ _ _ _ Hhigh). iNext.
      iDestruct (forget_integer with "Hk") as "Hk".
      rewrite /ua_high. by iApply (wps_uj_save with "Hlen Ha HP Hk Hnext").
    - apply bool_decide_eq_false_1 in Hgt.
      rewrite Z.min_r; last by rewrite /adjust_bound; destruct (Z.ltb_spec j 0); lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. iApply (wps_goto _ _ _ _ Hother). iNext.
      by iApply (wps_ua_adjust _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hadd Hpos Hclamp Hkeep
        with "Hlen Ha HP Hk Hnext").
  Qed.
End Clip.
