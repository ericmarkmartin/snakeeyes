From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask UnicodeRegisters
  UnicodeEqualFrame UnicodeEqualRange UnicodeEqualSelect.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma ue_finish bs j :
  (j ≤ length bs)%nat ->
  equal_utf8 [] (ue_rest bs j) = bool_to_Z (bool_decide (j = length bs)).
Proof.
  intros Hj. have Hlen := ue_rest_length bs j. rewrite /character_count in Hlen.
  destruct (ue_rest bs j); cbn [length] in Hlen.
  - rewrite bool_decide_true; [done|lia].
  - rewrite bool_decide_false; [done|lia].
Qed.

Section Iteration.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Lemma ue_free_loop f p x i q β bs j :
    ue_side f p x -∗ integer_field (f "i") i64 i -∗
    f "ch" ↦|it_layout u32| -∗ ue_span (f "s") (f "ends") q β bs j -∗
    ue_loop_slots f ∗ q ↦{β} scan_bytes bs.
  Proof.
    iIntros "Hside Hi Hch (Hs & Hend & Hraw)".
    iDestruct (unicode_release_registers with "Hside") as "[Hk Hd]".
    iPoseProof (forget_integer with "Hi") as "Hi".
    iPoseProof (forget_word with "Hs") as "Hs".
    iPoseProof (forget_word with "Hend") as "Hend". by iFrame.
  Qed.

  Lemma wps_ue_more e a b c f i n Φ :
    integer_field (f "i") i64 i -∗ integer_field (f "len") i64 n -∗
    (integer_field (f "i") i64 i -∗ integer_field (f "len") i64 n -∗
      WPs Goto (if decide (i < n) then "#5" else "#6") {{ ue_blocks e a b c f, Φ }}) -∗
    WPs Goto "#4" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros "Hi Hn Hnext". ue_go. wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi".
    iApply wp_right_operand. iApply (wp_read_integer with "Hn"). iIntros (w Hw) "Hn".
    iApply (wp_int_lt _ _ _ _ _ _ Hv Hw). iNext.
    iSpecialize ("Hnext" with "Hi Hn"). destruct (decide (i < n)).
    - rewrite bool_decide_true; last done. by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last done. by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.

  Lemma wps_ue_again e a b c f i n Φ :
    i < n -> n ∈ i64 -> integer_field (f "i") i64 i -∗
    (integer_field (f "i") i64 (i+1) -∗ WPs Goto "#4" {{ ue_blocks e a b c f, Φ }}) -∗
    WPs Goto "#7" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hlt Hn) "(%Hl & %v & %Hv & Hi) Hnext". ue_go. ue_go.
    iApply (wps_increment _ _ _ _ _ _ _ Hl Hv Hlt Hn with "Hi").
    iIntros (w Hw) "Hi". iApply "Hnext". iSplit; first done. iExists w. by iFrame.
  Qed.

  Lemma wps_ue_finish e a b c f q β bs j Φ :
    ue_range bs j ->
    ue_span (f "s") (f "ends") q β bs j -∗
    (ue_span (f "s") (f "ends") q β bs j -∗
      Φ (i2v (equal_utf8 [] (ue_rest bs j)) i32)) -∗
    WPs Goto "#6" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros ([[Hn Hj] _]) "Hspan Hnext". rewrite ue_finish //. ue_go. wps_bind.
    iApply (wp_ue_end_test _ _ _ _ _ _ _ _ Hn Hj (Nat.le_refl _) with "Hspan").
    iIntros "Hspan". iApply wps_return. by iApply "Hnext".
  Qed.
End Iteration.
