From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Payload UnicodeClass UnicodeJoinSource UnicodeSliceSpan
  UnicodeTailFrame UnicodeTailRoute UnicodeTailPoints UnicodeTailLoad UnicodeTailRange
  UnicodeTailCompare UnicodeTailChoice.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma ut_signed_length c s : ul_sized c s -> character_count s ≤ max_int i64.
Proof.
  rewrite /ul_sized /character_count. have [_ [[Hk _] _]] := class_footprint c. nia.
Qed.

Lemma ut_byte_limits c s t off :
  ul_sized c s -> ut_window s t off -> 0 < character_count t ->
  class_kind c * off ∈ i64 ∧ class_kind c * character_count t ∈ i64 ∧
  class_kind c * character_count t ∈ u64.
Proof.
  intros Hsize [Hlo Hhi] Hn. split; first by apply (ul_offset_fits c s); last lia.
  have [_ [[Hk _] _]] := class_footprint c.
  rewrite /ul_sized in Hsize. change (class_kind c * character_count s ≤ 2^63-1) in Hsize.
  split; [change (-2^63 ≤ class_kind c * character_count t ≤ 2^63-1)|
    change (0 ≤ class_kind c * character_count t ≤ 2^64-1)]; nia.
Qed.

Section Same.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma wps_ut_same e f p q x y s t i j dir off P :
    ul_sized (ui_class x) s -> ut_window s t off -> 0 < character_count t ->
    ut_equal_kind x y = true ->
    ut_access e q y P -∗ reads_size P (call_ptr (ut_length e) q) (character_count t) -∗
    ut_comparable e p q x y s t P -∗ ut_args f p q i j dir -∗
    ut_prepared f p q x y off (character_count t - 1) -∗ P -∗
    WPs Goto "#8" {{ ut_blocks e f, ut_answer f P (ut_test s t off) }}.
  Proof.
    iIntros (Hsize Hwin Hn Hsame) "[#Hkind _] Hlen Hcompare (Hp & Hq & Hi & Hj & Hd)
      (([Hlk Hld] & [Hrk Hrd]) & [Ho Hlast] & Hk) HP".
    apply bool_decide_eq_true_1 in Hsame.
    have [Hoff [Hcount Hu]] := ut_byte_limits _ _ _ _ Hsize Hwin Hn.
    rewrite Hsame in Hoff Hcount Hu.
    iDestruct ("Hcompare" $! off with "[] [] [] HP") as "(HP & Hb & Hcall)"; try done.
    iEval (rewrite /ul_start Hsame) in "Hb". iEval (rewrite /ul_start Hsame) in "Hcall".
    ut_jump. wps_bind. iApply wp_right_operand.
    iApply (wp_ut_comparison _ _ _ _ _ _ _ _ _ _ _ Hoff Hcount Hu
      with "Hb Hkind Hlen Hcall [$Hld $Ho $Hq $Hrd] HP").
    iIntros (v z Hv Hresult) "(Hld & Ho & Hq & Hrd) HP".
    iApply (wp_int_eq _ _ _ 0 z); [done|done|]. iNext. iApply wps_return.
    iDestruct (ut_discard f p q x y off (character_count t - 1)
      with "[$Hlk $Hld $Hrk $Hrd $Ho $Hlast $Hk]") as "Hlocals".
    rewrite /ut_answer. iApply (ut_finish f p q i j dir with "[$Hp $Hq $Hi $Hj $Hd] Hlocals").
    iFrame. by rewrite i2v_bool_Some Hresult.
  Qed.
End Same.
