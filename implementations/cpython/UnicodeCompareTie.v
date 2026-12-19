From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells NamedLocals
  UnicodeOrder UnicodeComparePlan UnicodeCompareFrame UnicodeCompareInit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Ltac uo_go :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Tie.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (f : var_name -> loc).

  (* A nonzero comparison returns from the worker immediately. The
     outer switch reaches the common length comparison only on zero. *)
  Definition uo_tail Q Φ score :=
    if bool_decide (score = 0) then (WPs Goto "#1" {{ Q, Φ }})%I else Φ (i2v score i32).

  Lemma wps_uo_by_length e a b f n m Φ :
    integer_field (f "len1") i64 n -∗ integer_field (f "len2") i64 m -∗
    (f "len1" ↦|it_layout i64| -∗ f "len2" ↦|it_layout i64| -∗
      Φ (i2v (uo_balance n m) i32)) -∗
    WPs Goto "#1" {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros "Hn Hm Hnext". uo_go. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (wp_read_integer with "Hm"). iIntros (w Hw) "Hm".
    iApply (wp_int_eq _ _ _ _ _ _ Hv Hw). iNext.
    iEval (rewrite /uo_balance /uo_score) in "Hnext".
    destruct (bool_decide (n = m)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. uo_go. iApply wps_return.
      iApply ("Hnext" with "[Hn] [Hm]"); by iApply forget_integer.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. uo_go. uo_go.
      wps_bind. iApply wp_left_operand.
      iApply (wp_read_integer with "Hn"). iIntros (x Hx) "Hn".
      iApply wp_right_operand. iApply (wp_read_integer with "Hm"). iIntros (y Hy) "Hm".
      iApply (wp_int_lt _ _ _ _ _ _ Hx Hy). iNext.
      iDestruct (forget_integer with "Hn") as "Hn". iDestruct (forget_integer with "Hm") as "Hm".
      destruct (bool_decide (n < m)).
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. uo_go.
        wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. by iApply ("Hnext" with "Hn Hm").
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. uo_go.
        iApply wps_return. by iApply ("Hnext" with "Hn Hm").
  Qed.

  Lemma uo_finish e a b f n m d r len score Φ :
    uo_saved a b f n m -∗ uo_spans f d r len -∗ uo_pool f -∗
    Φ (i2v (uo_break_tie score (uo_balance n m)) i32) -∗
    uo_tail (uo_blocks e a b f) (uo_post a b f Φ) score.
  Proof.
    iIntros "(Ha & Hb & Hk & Hj & Hn & Hm) (Hd & Hr & Hl) Hpool Hout".
    iDestruct (forget_word with "Hd") as "Hd". iDestruct (forget_word with "Hr") as "Hr".
    iDestruct (forget_integer with "Hl") as "Hl".
    iAssert (f "len1" ↦|it_layout i64| -∗ f "len2" ↦|it_layout i64| -∗
      uo_post a b f Φ (i2v (uo_break_tie score (uo_balance n m)) i32))%I
      with "[Ha Hb Hk Hj Hd Hr Hl Hpool Hout]" as "Hclose".
    { iIntros "Hn Hm". iSplitL "Ha"; first done. iSplitL "Hb"; first done.
      iSplitR "Hout"; last done. iSplitR "Hpool"; last done.
      iApply (big_sepL_cons). iSplitL "Hk"; first done.
      iApply (big_sepL_cons). iSplitL "Hj"; first done.
      iApply (big_sepL_cons). iSplitL "Hd"; first done.
      iApply (big_sepL_cons). iSplitL "Hr"; first done.
      iApply (big_sepL_cons). iSplitL "Hn"; first done.
      iApply (big_sepL_cons). iSplitL "Hm"; first done.
      iApply (big_sepL_cons). iSplitL "Hl"; done. }
    rewrite /uo_tail. iEval (rewrite /uo_break_tie) in "Hclose". destruct (bool_decide (score = 0)).
    - by iApply (wps_uo_by_length with "Hn Hm Hclose").
    - iApply ("Hclose" with "[Hn] [Hm]"); by iApply forget_integer.
  Qed.
End Tie.
