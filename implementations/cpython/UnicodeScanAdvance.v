From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Input UCS4Step
  UnicodeScanClass UnicodeScanWindow UnicodeScanFrame UnicodeScanTest UnicodeScanSave.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma us_test_lookup w f group :
  us_blocks w f !! us_test group =
    Some (if{IntOp i32, None}:
      (use{PtrOp} (Val (sf_p f))) <{PtrOp, PtrOp, i32} (use{PtrOp} (Val (us_bound f group)))
      then Goto (us_step group) else Goto (us_exit group))%E.
Proof. by destruct w, group. Qed.

Lemma us_move_lookup w f group :
  us_blocks w f !! us_forward group =
    Some (ucs_move (sf_p f) (us_width w) (step_units group) (Goto (us_again w group))).
Proof. by destruct w, group. Qed.

Section Advance.
  Context `{!refinedcG Σ}.

  Lemma wps_us_move w f group d s R Φ :
    length s = step_units group ->
    us_window d (us_width w) s R -∗ pointer_word (sf_p f) d -∗ R -∗
    (pointer_word (sf_p f) (source_at d (us_width w) (length s)) -∗ R -∗
      WPs Goto (us_test group) {{ us_blocks w f, Φ }}) -∗
    WPs Goto (us_pass group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hsize) "#Hwindow Hp HR Hnext".
    iDestruct ("Hwindow" with "HR") as (q P _) "(Hsrc & HP & Hclose)".
    iDestruct (source_end_bounds with "Hsrc") as "#Hb".
    iApply (wps_goto _ _ _ (Goto (us_forward group))); first by destruct w, group. iNext.
    iApply (wps_goto _ _ _ _ (us_move_lookup w f group)). iNext. rewrite -Hsize.
    iApply (wps_ucs_move with "Hb Hp"); first by rewrite Hsize; destruct group.
    iIntros "Hp". iApply wps_us_again.
    by iApply ("Hnext" with "Hp (Hclose Hsrc HP)").
  Qed.

  Lemma wps_us_test w f group d s R Φ :
    us_window d (us_width w) s R -∗ pointer_word (sf_p f) d -∗
    pointer_word (us_bound f group) (source_at d (us_width w) (length s)) -∗ R -∗
    (pointer_word (sf_p f) d -∗ pointer_word (us_bound f group) (source_at d (us_width w) (length s)) -∗
     R -∗ WPs Goto (if bool_decide (0 < character_count s) then us_step group else us_exit group)
      {{ us_blocks w f, Φ }}) -∗
    WPs Goto (us_test group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros "#Hwindow Hp Hz HR Hnext".
    iApply (wps_goto _ _ _ _ (us_test_lookup w f group)). iNext.
    wps_bind. iApply (wp_us_compare with "Hwindow Hp Hz HR"). iIntros "Hp Hz HR".
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iSpecialize ("Hnext" with "Hp Hz HR"). by destruct (bool_decide (0 < character_count s)).
  Qed.
End Advance.
