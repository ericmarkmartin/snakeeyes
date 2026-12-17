From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import IndexBounds IntegerCell ReserveCells Payload UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition ua_negative a join yes no :=
  (if{IntOp i32, join}: negative_index a then Goto yes else Goto no)%E.

Definition ua_relative api a (k : loc) clamp keep :=
  (Val k <-{IntOp i64} (use{IntOp i64} (Val k)) +{IntOp i64, IntOp i64} (size_call_expr api a);
    ua_negative k None clamp keep)%E.

Definition ua_reset (k : loc) target :=
  (Val k <-{IntOp i64} UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32); Goto target)%E.

Section Adjust.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_ua_negative k i join yes no Q Φ :
    integer_field k i64 i -∗
    (integer_field k i64 i -∗
      WPs Goto (if bool_decide (i < 0) then yes else no) {{ Q, Φ }}) -∗
    WPs ua_negative k join yes no {{ Q, Φ }}.
  Proof.
    iIntros "(%Hk & %v & %Hv & Hk) Hnext". rewrite /ua_negative. wps_bind.
    iApply (read_negative_index _ _ _ Hk Hv with "Hk"). iIntros (w Hw) "Hk".
    iApply (wps_if _ _ _ _ _ _ _ _ Hw).
    destruct (bool_decide (i < 0)); iApply "Hnext"; iSplit; try done; iExists v; by iFrame.
  Qed.

  (* The negative-bound arms of ADJUST_INDICES in the Unicode search
     routines have identical arithmetic and different branch labels.
     Signed addition is safe even when the original bound is MIN. *)
  Lemma wps_ua_adjust api a p k P n i join add pos clamp keep target Q Φ :
    0 ≤ n ->
    Q !! add = Some (ua_relative api a k clamp keep) ->
    Q !! pos = Some (Goto target) -> Q !! clamp = Some (ua_reset k target) ->
    Q !! keep = Some (Goto target) ->
    reads_size P (call_ptr api p) n -∗ pointer_word a p -∗ P -∗ integer_field k i64 i -∗
    (pointer_word a p -∗ P -∗ integer_field k i64 (adjust_bound n i) -∗ WPs Goto target {{ Q, Φ }}) -∗
    WPs ua_negative k join add pos {{ Q, Φ }}.
  Proof.
    iIntros (Hn Hadd Hpos Hclamp Hkeep) "#Hlen Ha HP Hk Hnext".
    iApply (wps_ua_negative with "Hk"). iIntros "Hk". rewrite /adjust_bound.
    destruct (Z.ltb_spec i 0) as [Hi|Hi].
    2: { rewrite bool_decide_false; last lia. iApply (wps_goto _ _ _ _ Hpos). iNext.
         by iApply ("Hnext" with "Ha HP Hk"). }
    rewrite bool_decide_true; last done. iApply (wps_goto _ _ _ _ Hadd). iNext.
    rewrite /ua_relative. wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iPoseProof (read_uj_value _ _ a with "Hlen") as "#Hget".
    iApply wp_right_operand. iApply ("Hget" with "[$Ha $HP]"). iIntros (w Hw) "[Ha HP]".
    have Hfit : (i + n) ∈ i64.
    { have Hi' := val_to_Z_in_range _ _ _ Hv. have Hn' := val_to_Z_in_range _ _ _ Hw.
      change (-2^63 ≤ i ≤ 2^63-1) in Hi'. change (-2^63 ≤ n ≤ 2^63-1) in Hn'.
      change (-2^63 ≤ i+n ≤ 2^63-1). lia. }
    iApply (wp_int_arithop _ _ _ _ i n (i+n)); [done|done|done|done|]. iIntros (r Hr). iNext.
    iDestruct (forget_integer with "Hk") as "Hk".
    iApply (wps_set_integer _ _ _ (i+n) with "Hk"); first by rewrite (val_to_of_Z _ _ _ _ Hr).
    iIntros "Hk". iApply (wps_ua_negative with "Hk"). iIntros "Hk".
    destruct (bool_decide (i+n < 0)) eqn:Hsign.
    - apply bool_decide_eq_true_1 in Hsign. rewrite Z.max_l; last lia.
      iApply (wps_goto _ _ _ _ Hclamp). iNext. rewrite /ua_reset.
      iDestruct (forget_integer with "Hk") as "Hk".
      iApply (wps_set_cast with "Hk"); [done|done|]. iIntros "Hk".
      by iApply ("Hnext" with "Ha HP Hk").
    - apply bool_decide_eq_false_1 in Hsign. rewrite Z.max_r; last lia.
      iApply (wps_goto _ _ _ _ Hkeep). iNext.
      rewrite (Z.add_comm n i). by iApply ("Hnext" with "Ha HP Hk").
  Qed.
End Adjust.
