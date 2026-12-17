From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeJoinProbe UnicodeJoinText
  UnicodeClass UnicodeUnit UCS4Widen UnicodeScanClass UnicodeScanBits UnicodeScanRead UnicodeScanFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition us_forward (group : bool) := if group then "#16" else "#7".
Definition us_exceed (group : bool) := if group then "#17" else "#8".
Definition us_pass (group : bool) := if group then "#24" else "#15".

Definition us_after group c block :=
  if decide (uj_fits c block) then us_pass group else us_exceed group.

Definition us_mask_stmt w f group (x : expr) :=
  (if{IntOp u32, Some (us_forward group)}:
    (us_cast w (unit_type (us_width w)) u32 x) &{IntOp u32, IntOp u32}
      (use{IntOp u32} (Val (sf_mask f)))
    then Goto (us_exceed group) else Goto (us_pass group))%E.

Section Test.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma read_us_register a it n :
    ⊢ uj_value (integer_field a it n) (use{IntOp it} (Val a))%E it n.
  Proof. iIntros "!>" (Φ). iApply wp_read_integer. Qed.

  Lemma wps_us_mask w f group x c block R Q Φ :
    c ≠ CompactWide -> Forall (λ a, a ∈ unit_type (us_width w)) block ->
    uj_value R x (unit_type (us_width w)) (us_bits block) -∗
    integer_field (sf_mask f) u32 (us_mask c) -∗ R -∗
    (integer_field (sf_mask f) u32 (us_mask c) -∗ R -∗
      WPs Goto (us_after group c block) {{ Q, Φ }}) -∗
    WPs us_mask_stmt w f group x {{ Q, Φ }}.
  Proof.
    iIntros (Hc Hfit) "#Hvalue Hmask HR Hnext".
    have Hwide := unit_widens _ _ (us_bits_fit w _ Hfit).
    iPoseProof (read_us_cast w (unit_type (us_width w)) u32 _ _ _ ltac:(by intros ->) Hwide with "Hvalue") as "#Hbits".
    rewrite /us_mask_stmt. wps_bind. iApply wp_left_operand.
    iApply ("Hbits" with "HR"). iIntros (u Hu) "HR".
    iApply wp_right_operand. iApply (wp_read_integer with "Hmask"). iIntros (v Hv) "Hmask".
    iApply (wp_int_arithop _ _ _ _ (us_bits block) (us_mask c)
      (Z.land (us_bits block) (us_mask c))); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply (wps_if _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr)).
    iSpecialize ("Hnext" with "Hmask HR").
    have Hpass := us_group_pass _ _ _ Hc Hfit.
    iEval (rewrite /us_after) in "Hnext". destruct (decide (uj_fits c block)) as [Hall|Hbad].
    - by rewrite (proj2 Hpass Hall).
    - rewrite bool_decide_true; first done. by intros H; apply Hbad, (proj1 Hpass).
  Qed.
End Test.
