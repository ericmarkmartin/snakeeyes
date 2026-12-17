From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack TwoArgs Branch IntBranch.
From SnakeEyes.CPython Require Import IndexBounds IntegerCell TruthOps UnicodeClass UnicodeMaximum
  UnicodeUnit UnicodeUnitFrame UnicodeUnitRoute UnicodeUnitCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uu_route_for width c :=
  match width, class_width c with
  | ShortWidth, ByteWidth => Some Shrink21
  | LongWidth, ByteWidth => Some Shrink41
  | LongWidth, ShortWidth => Some Shrink42
  | _, _ => None
  end.

Definition uu_next width c :=
  match uu_route_for width c with Some route => uu_enter route | None => uu_equal width end.

Lemma uu_destination width c :
  class_limit c ∈ unit_type width ->
  match uu_route_for width c with
  | Some route => uu_source route = width ∧ uu_target route = class_width c
  | None => width = class_width c
  end.
Proof.
  destruct width, c; try done.
  all: intros H; exfalso; vm_compute in H; intuition easy.
Qed.

Section Branch.
  Context `{!refinedcG Σ}.

  Lemma wps_uu_four e f c Φ :
    integer_field (uf_max f) u32 (class_limit c) -∗
    (integer_field (uf_max f) u32 (class_limit c) -∗
      WPs Goto (uu_next LongWidth c) {{ uu_blocks e LongWidth f, Φ }}) -∗
    WPs Goto "#3" {{ uu_blocks e LongWidth f, Φ }}.
  Proof.
    iIntros "Hm Hnext". indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hm"). iIntros (v Hv) "Hm".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 256 u32) 256); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ _ 256); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (decide (class_limit c < 256)) as [Ht|Ht].
    - rewrite (bool_decide_eq_true_2 _ Ht). iSpecialize ("Hnext" with "Hm").
      by destruct c; try done; simpl in Ht; lia.
    - rewrite (bool_decide_eq_false_2 _ Ht). indexed_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_read_integer with "Hm"). iIntros (w Hw) "Hm".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 65536 u32) 65536); [done|done|]. iNext.
      iApply (wp_int_lt _ _ _ _ 65536); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
      iSpecialize ("Hnext" with "Hm"). by destruct c; try done; simpl in Ht; lia.
  Qed.

  Lemma wps_uu_branch e width f c Φ :
    integer_field (uf_max f) (unit_type width) (class_limit c) -∗
    (integer_field (uf_max f) (unit_type width) (class_limit c) -∗
      WPs Goto (uu_next width c) {{ uu_blocks e width f, Φ }}) -∗
    WPs Goto "#3" {{ uu_blocks e width f, Φ }}.
  Proof.
    destruct width.
    - iIntros "Hm Hnext". by iApply "Hnext".
    - iIntros "Hm Hnext". indexed_jump. wps_bind. iApply wp_left_operand.
      iApply wp_operand. iApply (wp_read_integer with "Hm"). iIntros (v Hv) "Hm".
      iApply (wp_integer_cast _ _ _ _ _ Hv); first by destruct c.
      iIntros (w Hw). iApply (wp_int_ge _ _ _ _ 256); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
      iSpecialize ("Hnext" with "Hm"). by destruct c.
    - by apply wps_uu_four.
  Qed.
End Branch.
