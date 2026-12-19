From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import TruthOps IntegerCell UCS4Input UnicodeComparePlan
  UnicodeCompareFrame UnicodeCompareSwitch UnicodeCompareInit UnicodeCompareInline UnicodeCompareTie
  UnicodeCompareWords UnicodeCompareCall UnicodeCompareSign.

Local Open Scope Z_scope.

Section Library.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_uo_positive e a b f wide z Φ :
    0 ≤ z -> integer_field (uo_comparison f wide) i32 z -∗
    (uo_comparison f wide ↦|it_layout i32| -∗
      uo_tail (uo_blocks e a b f) Φ (Z.sgn z)) -∗
    WPs Goto (uo_nonneg (uo_sign_path wide)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hnonneg) "Hz Hnext".
    iApply (wps_goto _ _ _ _ (uo_nonneg_lookup _ _ _ _ _)). iNext.
    iApply (wps_goto _ _ _ _ (uo_positive_lookup _ _ _ _ _)). iNext.
    rewrite /uo_end_sign. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hz"). iIntros (v Hv) "Hz".
    iApply (wp_order _ _ _ z 0 true); [done|done|]. iNext.
    iDestruct (forget_integer with "Hz") as "Hz". iSpecialize ("Hnext" with "Hz").
    destruct (bool_decide (z > 0)) eqn:Hpos.
    - apply bool_decide_eq_true_1 in Hpos.
      have Hsign : Z.sgn z = 1 by destruct z; try done; lia.
      iEval (rewrite Hsign) in "Hnext". iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ _ (uo_pos_lookup _ _ _ _ _)). iNext. by iApply wps_return.
    - apply bool_decide_eq_false_1 in Hpos. have -> : z = 0 by lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ _ (uo_zero_lookup _ _ _ _ _)). iNext.
      iApply (wps_goto _ _ _ _ (uo_break_lookup _ _ _ _ _)). iNext.
      iApply (wps_goto _ _ _ _ (uo_resume_lookup _ _ _ _ _)). by iNext.
  Qed.

  (* An arbitrary nonzero int of the right sign is sufficient. *)
  Lemma wps_uo_library e a b f wide d r α β s t Φ :
    length s = length t ->
    uo_native d (uo_width wide) s -> uo_native r (uo_width wide) t ->
    uo_service e wide -∗ uo_spans f d r (character_count s) -∗ uo_free f (uo_external wide) -∗
    d ↦{α} native_units (uo_width wide) s -∗ r ↦{β} native_units (uo_width wide) t -∗
    (uo_spans f d r (character_count s) -∗ uo_free f (uo_external wide) -∗
      d ↦{α} native_units (uo_width wide) s -∗ r ↦{β} native_units (uo_width wide) t -∗
      uo_tail (uo_blocks e a b f) Φ (compare_text s t)) -∗
    WPs Goto (uo_entry (uo_external wide)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hlen Hs Ht) "Hlib Hspan Hcmp Hs Ht Hnext".
    iApply (wps_goto _ _ _ _ (uo_sign_lookup _ _ _ _ _)). iNext.
    rewrite /uo_begin_sign. wps_bind.
    iApply (wp_uo_call _ _ _ _ _ _ _ _ _ _ Hlen Hs Ht with "Hlib Hspan Hs Ht").
    iIntros (u z Hu Hsign) "Hspan Hs Ht". iEval (rewrite uo_private) in "Hcmp".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hu with "Hcmp"). iIntros "Hcmp".
    iEval (rewrite uo_private -Hsign) in "Hnext".
    iAssert (uo_comparison f wide ↦|it_layout i32| -∗
      uo_tail (uo_blocks e a b f) Φ (Z.sgn z))%I with "[Hnext Hspan Hs Ht]" as "Hnext".
    { iIntros "Hcmp". by iApply ("Hnext" with "Hspan Hcmp Hs Ht"). }
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hcmp"). iIntros (v Hv) "Hcmp".
    iApply (wp_order _ _ _ z 0 false); [done|done|]. iNext.
    destruct (bool_decide (z < 0)) eqn:Hneg.
    - apply bool_decide_eq_true_1 in Hneg.
      have Hsgn : Z.sgn z = -1 by destruct z; try done; lia.
      iEval (rewrite Hsgn) in "Hnext".
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ _ (uo_neg_lookup _ _ _ _ _)). iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return. iApply "Hnext". by iApply forget_integer.
    - apply bool_decide_eq_false_1 in Hneg.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply (wps_uo_positive _ _ _ _ _ z _ ltac:(lia) with "Hcmp Hnext").
  Qed.
End Library.
