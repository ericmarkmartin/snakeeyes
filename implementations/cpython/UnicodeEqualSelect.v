From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeRegisters UnicodeJoinProbe
  UnicodeJoinSource UnicodeJoinMeasure UnicodeLocalRead UnicodeEqualEncoding UnicodeEqualExpression
  UnicodeEqualBlocks UnicodeEqualFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Select.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Lemma wps_ue_threshold k ch n join yes no Q Φ :
    0 ≤ n ≤ 65536 ->
    integer_field k u32 ch -∗
    (integer_field k u32 ch -∗ WPs (if ch <? n then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: ue_ch k <{IntOp u32, IntOp u32, i32} ue_literal n
      then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hn) "Hch Hnext". wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hch"). iIntros (v Hv) "Hch".
    iApply wp_right_operand. iPoseProof (read_ue_literal emp _ Hn) as "#Hlit".
    iApply ("Hlit" with "[]"); first done. iIntros (w Hw) "_".
    iApply (wp_int_lt _ _ _ _ _ _ Hv Hw). iNext.
    destruct (Z.ltb_spec ch n).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply "Hnext".
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply "Hnext".
  Qed.

  Definition ue_side f p x :=
    unicode_registers_at (f "kind") (f "data") (class_kind (ui_class x)) (ui_payload p x).

  Lemma wps_ue_visit e a b c f p x s pos ch Φ :
    s !! pos = Some ch ->
    unicode_indexed (ue_read e) p x s (uj_source p x) -∗
    ue_side f p x -∗ integer_field (f "i") i64 (Z.of_nat pos) -∗
    f "ch" ↦|it_layout u32| -∗ uj_source p x -∗
    (ue_side f p x -∗ integer_field (f "i") i64 (Z.of_nat pos) -∗
      integer_field (f "ch") u32 ch -∗ uj_source p x -∗
      WPs Goto (ue_check_at (ue_form ch)) {{ ue_blocks e a b c f, Φ }}) -∗
    WPs Goto "#5" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hlookup) "#Hread Hside Hi Hch Hs Hnext".
    iPoseProof (unicode_fetch_local _ (f "kind") (f "data") p x s _ _ _ _ ch
      (Nat2Z.is_nonneg pos) ltac:(by rewrite Nat2Z.id) with "Hread []") as "#Hget".
    { iApply (read_uj_local (f "i") pos). }
    ue_go. wps_bind. iApply ("Hget" with "[$Hside $Hs $Hi]").
    iIntros (v Hv) "(Hside & Hs & Hi)".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hch"). iIntros "Hch".
    iSpecialize ("Hnext" with "Hside Hi"). rewrite /ue_form.
    iApply (wps_ue_threshold _ _ 128 with "Hch"); first done.
    iIntros "Hch". destruct (ch <? 128); first by iApply ("Hnext" with "Hch Hs").
    ue_go. iApply (wps_ue_threshold _ _ 2048 with "Hch"); first done.
    iIntros "Hch". destruct (ch <? 2048); first by iApply ("Hnext" with "Hch Hs").
    ue_go. iApply (wps_ue_threshold _ _ 65536 with "Hch"); first done.
    iIntros "Hch". destruct (ch <? 65536); by iApply ("Hnext" with "Hch Hs").
  Qed.
End Select.
