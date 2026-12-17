From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeJoinSource
  UnicodeTailFrame UnicodeTailRoute UnicodeTailPoints UnicodeTailLoad UnicodeTailRange
  UnicodeTailRead UnicodeTailEndpoints.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ut_equal_kind x y := bool_decide (class_kind (ui_class x) = class_kind (ui_class y)).

Section Choose.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_ut_kind e f p q x y Φ :
    ut_sides f p q x y -∗
    (ut_sides f p q x y -∗
      WPs Goto (if ut_equal_kind x y then "#8" else "#9") {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#7" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros "([Hlk Hld] & Hrk & Hrd) Hnext".
    ut_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hlk"). iIntros (l Hl) "Hlk". iApply wp_right_operand.
    iApply (wp_read_integer with "Hrk"). iIntros (r Hr) "Hrk".
    iApply (wp_int_eq _ _ _ _ _ _ Hl Hr). iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (ut_equal_kind x y))); first apply i2v_bool_Some.
    iSpecialize ("Hnext" with "[$Hlk $Hld $Hrk $Hrd]"). by destruct (ut_equal_kind x y).
  Qed.

  (* A mismatching endpoint returns before checking the widths.
     A hit reaches either the byte comparator or the scalar loop. *)
  Lemma wps_ut_end e f p q x y s t i j dir off P :
    character_count s ≤ max_int i64 -> ut_window s t off -> 0 < character_count t ->
    ut_readable e p x s P -∗ ut_readable e q y t P -∗
    ut_args f p q i j dir -∗ ut_prepared f p q x y off (character_count t - 1) -∗ P -∗
    (⌜ut_seen s t off 1⌝ -∗ ⌜ut_last_seen s t off⌝ -∗
      ut_args f p q i j dir -∗ ut_prepared f p q x y off (character_count t - 1) -∗ P -∗
      WPs Goto (if ut_equal_kind x y then "#8" else "#9")
        {{ ut_blocks e f, ut_answer f P (ut_test s t off) }}) -∗
    WPs Goto "#5" {{ ut_blocks e f, ut_answer f P (ut_test s t off) }}.
  Proof.
    iIntros (Hmax Hwin Hn) "Hx Hy Hargs (Hsides & Hidx & Htmp) HP Hnext".
    iDestruct (ut_endpoints _ f _ _ _ _ _ _ _ _ Hmax Hwin Hn with "Hx Hy")
      as (hit Htest) "#Hflag".
    ut_jump. wps_bind.
    iApply ("Hflag" with "[$Hsides $HP $Hidx]"). iIntros (v Hv) "(Hsides & HP & Hidx)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct hit.
    - destruct Htest as [Hfirst Hlast]. iApply (wps_ut_kind with "Hsides"). iIntros "Hsides".
      by iApply ("Hnext" with "[] [] Hargs [$Hsides $Hidx $Htmp] HP").
    - iDestruct (ut_discard _ _ _ _ _ _ _ with "[$Hsides $Hidx $Htmp]") as "Hlocals".
      ut_jump. ut_jump. iApply wps_return. rewrite Htest /ut_answer.
      iApply (ut_finish with "Hargs Hlocals"). by iFrame.
  Qed.
End Choose.
