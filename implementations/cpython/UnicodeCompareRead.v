From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell SequenceCheck UCS4Widen UnicodeUnit
  UnicodeOrder UnicodeCompareLabels UnicodeCompareBlocks UnicodeCompareSetup.

Local Open Scope Z_scope.

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uo_unit_at d α width c := (d ↦{α} i2v c (unit_type width))%I.

  Lemma wp_uo_unit a d width α c Φ :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width ->
    pointer_word a d -∗ uo_unit_at d α width c -∗
    (pointer_word a d -∗ uo_unit_at d α width c -∗ Φ (i2v c u32)) -∗
    WP uo_unit a width {{ Φ }}.
  Proof.
    iIntros (Hd Hfit) "Ha Hd Hnext".
    destruct width.
    - iApply (wp_ucs_widen _ _ _ _ ByteWidth _ _ Hd Hfit with "[] Ha Hd Hnext"). iApply read_cursor.
    - iApply (wp_ucs_widen _ _ _ _ ShortWidth _ _ Hd Hfit with "[] Ha Hd Hnext"). iApply read_cursor.
    - rewrite /uo_unit. wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (wp_deref with "Hd"); [by right|apply val_to_of_loc|done|exact (i2v_length _ _)|].
      iNext. iIntros (st) "Hd".
      have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hfit).
      rewrite (mem_cast_id_int _ _ _ Hv). by iApply ("Hnext" with "Ha Hd").
  Qed.

  Lemma wps_uo_get t d r z x y α β c h join yes no Q Φ :
    has_layout_loc d (it_layout (unit_type x)) -> c ∈ unit_type x ->
    has_layout_loc r (it_layout (unit_type y)) -> h ∈ unit_type y ->
    uo_ready t d r z -∗ uo_unit_at d α x c -∗ uo_unit_at r β y h -∗
    (uo_cursors t d r z -∗ uo_words t c h -∗
      uo_unit_at d α x c -∗ uo_unit_at r β y h -∗
      WPs Goto (if bool_decide (c ≠ h) then yes else no) {{ Q, Φ }}) -∗
    WPs uo_get t x y join yes no {{ Q, Φ }}.
  Proof.
    iIntros (Hd Hc Hr Hh) "((Hd & Hr & Hz) & Ha & Hb) Hx Hy Hnext".
    rewrite /uo_get. wps_bind.
    iApply (wp_uo_unit _ _ _ _ _ _ Hd Hc with "Hd Hx"). iIntros "Hd Hx".
    have Hu := val_to_of_Z _ _ _ _ (unit_encoded _ _ (unit_widens _ _ Hc)).
    iApply (wps_set_integer _ _ _ _ _ _ _ Hu with "Ha"). iIntros "Ha".
    wps_bind. iApply (wp_uo_unit _ _ _ _ _ _ Hr Hh with "Hr Hy"). iIntros "Hr Hy".
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ (unit_widens _ _ Hh)).
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hb"). iIntros "Hb".
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Ha"). iIntros (u Hleft) "Ha".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (v Hright) "Hb".
    iApply (wp_int_ne _ _ _ _ _ _ Hleft Hright). iNext.
    iSpecialize ("Hnext" with "[$Hd $Hr $Hz] [$Ha $Hb] Hx Hy").
    destruct (bool_decide (c ≠ h)).
    - by iApply (wps_if _ _ _ _ _ _ _ 1).
    - by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.

  Lemma uo_clear t d r z c h : uo_cursors t d r z -∗ uo_words t c h -∗ uo_ready t d r z.
  Proof.
    iIntros "$ [Hc Hh]". iSplitL "Hc"; by iApply forget_integer.
  Qed.

  Lemma wps_uo_mismatch t c h Q Φ :
    uo_words t c h -∗ (uo_words t c h -∗ Φ (i2v (uo_score c h) i32)) -∗
    WPs uo_mismatch t {{ Q, Φ }}.
  Proof.
    iIntros "[Hx Hy] Hnext". rewrite /uo_mismatch. wps_bind.
    set test := (uo_word (uo_c1 t) <{IntOp u32, IntOp u32, i32} uo_word (uo_c2 t))%E.
    wp_bind. subst test.
    iApply wp_left_operand. iApply (wp_read_integer with "Hx"). iIntros (v Hv) "Hx".
    iApply wp_right_operand. iApply (wp_read_integer with "Hy"). iIntros (w Hw) "Hy".
    iApply (wp_int_lt _ _ _ _ _ _ Hv Hw). iNext.
    iEval (rewrite /uo_score) in "Hnext". destruct (bool_decide (c < h)).
    - iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return. by iApply ("Hnext" with "[$Hx $Hy]").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      iApply wps_return. by iApply ("Hnext" with "[$Hx $Hy]").
  Qed.
End Read.
