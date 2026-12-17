From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Branch IntBranch.
From SnakeEyes.CPython Require Import TruthOps IntegerCell ReserveCells Payload UnicodeJoinProbe
  UnicodeTailFrame UnicodeTailRoute UnicodeTailPoints UnicodeTailBounds.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Range.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* Subtracting the needle length can make the last possible
     start negative. Both operands are nonnegative signed values. *)
  Lemma wps_ut_room e f p q i j dir m P Φ :
    0 ≤ j -> 0 ≤ m ->
    reads_size P (call_ptr (ut_length e) q) m -∗ ut_args f p q i j dir -∗ P -∗
    (ut_args f p q i (j-m) dir -∗ P -∗
      WPs Goto (if bool_decide (j-m < i) then "#21" else "#22") {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#2" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros (Hj Hm) "#Hlen (Hp & Hq & Hi & Hj & Hd) HP Hnext".
    ut_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hj"). iIntros (v Hv) "Hj".
    iPoseProof (read_uj_value _ _ (ut_sub f) with "Hlen") as "#Hget".
    iApply wp_right_operand. iApply ("Hget" with "[$Hq $HP]"). iIntros (w Hw) "[Hq HP]".
    have Hfit : (j-m) ∈ i64.
    { have Hj' := val_to_Z_in_range _ _ _ Hv. have Hm' := val_to_Z_in_range _ _ _ Hw.
      change (-2^63 ≤ j ≤ 2^63-1) in Hj'. change (-2^63 ≤ m ≤ 2^63-1) in Hm'.
      change (-2^63 ≤ j-m ≤ 2^63-1). lia. }
    iApply (wp_int_arithop _ _ _ _ j m (j-m)); [done|done|done|done|]. iIntros (r Hr). iNext.
    iDestruct (forget_integer with "Hj") as "Hj".
    iApply (wps_set_integer _ _ _ (j-m) with "Hj"); first by rewrite (val_to_of_Z _ _ _ _ Hr).
    iIntros "Hj". wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hj"). iIntros (u Hu) "Hj".
    iApply wp_right_operand. iApply (wp_read_integer with "Hi"). iIntros (x Hx) "Hi".
    iApply (wp_order _ _ _ _ _ false _ Hu Hx). iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (j-m < i)))); first apply i2v_bool_Some.
    iSpecialize ("Hnext" with "[$Hp $Hq $Hi $Hj $Hd] HP").
    by destruct (bool_decide (j-m < i)).
  Qed.

  Lemma wps_ut_empty e f p q i j dir m P Φ :
    reads_size P (call_ptr (ut_length e) q) m -∗ ut_args f p q i j dir -∗ P -∗
    (ut_args f p q i j dir -∗ P -∗
      WPs Goto (if bool_decide (m = 0) then "#19" else "#20") {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#3" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros "#Hlen (Hp & Hq & Hi & Hj & Hd) HP Hnext".
    ut_jump. wps_bind. iApply wp_left_operand.
    iPoseProof (read_uj_value _ _ (ut_sub f) with "Hlen") as "#Hget".
    iApply ("Hget" with "[$Hq $HP]"). iIntros (v Hv) "[Hq HP]".
    iApply wp_right_operand. iApply (wp_integer_cast _ _ 0); [done|done|].
    iIntros (z Hz). iApply (wp_int_eq _ _ _ _ _ _ Hv Hz). iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (m = 0)))); first apply i2v_bool_Some.
    iSpecialize ("Hnext" with "[$Hp $Hq $Hi $Hj $Hd] HP").
    by destruct (bool_decide (m = 0)).
  Qed.

  Definition ut_answer f P z := ut_post f (λ v, P ∗ ⌜val_to_Z v i32 = Some z⌝)%I.

  Lemma wps_ut_range e f p q s t i j dir P :
    reads_size P (call_ptr (ut_length e) p) (character_count s) -∗
    reads_size P (call_ptr (ut_length e) q) (character_count t) -∗
    ut_args f p q i j dir -∗ ut_locals f -∗ P -∗
    (let start := ut_start s i in let limit := ut_limit s t j in
     let off := ut_offset dir start limit in
     ⌜ut_window s t off⌝ -∗ ⌜0 < character_count t⌝ -∗
     ut_args f p q start limit dir -∗ ut_locals f -∗ P -∗
     WPs Goto "#4" {{ ut_blocks e f, ut_answer f P (ut_test s t off) }}) -∗
    WPs Goto "#0" {{ ut_blocks e f, ut_answer f P (search (Tail dir) s t i j) }}.
  Proof.
    iIntros "#Hx #Hy Hargs Hlocals HP Hmore". rewrite ut_search.
    have [_ [Hstop _]] := ut_bounds s i j.
    have Hlen : 0 ≤ character_count t by rewrite /character_count; lia.
    iApply (wps_ut_adjust with "Hx Hargs HP"). iIntros "Hargs HP".
    iApply (wps_ut_room _ _ _ _ _ _ _ _ _ _ Hstop Hlen with "Hy Hargs HP"). iIntros "Hargs HP".
    fold (ut_limit s t j). destruct (bool_decide (ut_limit s t j < ut_start s i)) eqn:Hshort.
    { ut_jump. iApply wps_return. rewrite /ut_answer. iApply (ut_finish with "Hargs Hlocals"). by iFrame. }
    apply bool_decide_eq_false_1 in Hshort.
    have Hwin := ut_window_selected s t i j dir ltac:(lia).
    ut_jump. iApply (wps_ut_empty with "Hy Hargs HP"). iIntros "Hargs HP".
    destruct (bool_decide (character_count t = 0)) eqn:Hempty.
    - apply bool_decide_eq_true_1 in Hempty. rewrite (ut_empty _ _ _ Hwin Hempty).
      ut_jump. iApply wps_return. rewrite /ut_answer. iApply (ut_finish with "Hargs Hlocals"). by iFrame.
    - apply bool_decide_eq_false_1 in Hempty.
      ut_jump. iApply ("Hmore" with "[] [] Hargs Hlocals HP"); [done|by iPureIntro; lia].
  Qed.
End Range.
