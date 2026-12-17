From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeMaximum UnicodeJoinText
  UnicodeScanClass UnicodeScanFrame UnicodeScanTest UnicodeScanSave.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma us_exceed_lookup w f group :
  us_blocks w f !! us_exceed group =
    Some (if{IntOp i32, Some (us_choose group)}:
      BinOp (EqOp i32) (IntOp u32) (IntOp u32) (use{IntOp u32} (Val (sf_mask f)))
      (use{IntOp u32} (Val (sf_last f)))
      then Goto (us_at_limit group) else Goto (us_more group))%E.
Proof. by destruct w, group. Qed.

Lemma us_choose_lookup w f group :
  us_blocks w f !! us_choose group =
    Some (if{IntOp i32, Some (us_resume group)}:
      BinOp (EqOp i32) (IntOp u32) (IntOp u32) (use{IntOp u32} (Val (sf_mask f))) (i2v 4294967168 u32)
      then Goto (us_latin group) else Goto (us_bmp group))%E.
Proof. by destruct w, group. Qed.

Section Raise.
  Context `{!refinedcG Σ}.

  Lemma wps_us_more w f group c Φ :
    c = CompactASCII ∨ c = CompactLatin ->
    us_state w f c -∗
    (us_state w f (us_next c) -∗ WPs Goto (us_test group) {{ us_blocks w f, Φ }}) -∗
    WPs Goto (us_more group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hc) "(Hl & Hch & Hm & Hb & Hu) Hnext".
    iApply (wps_goto _ _ _ (Goto (us_choose group))); first by destruct w, group. iNext.
    iApply (wps_goto _ _ _ _ (us_choose_lookup w f group)). iNext.
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hm"). iIntros (v Hv) "Hm".
    iApply (wp_int_eq _ _ _ _ (us_mask CompactASCII)); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iPoseProof (wps_us_update _ _ _ _ _ Hc with "[$Hl $Hch $Hm $Hb $Hu] Hnext") as "Hstep".
    by destruct Hc as [-> | ->].
  Qed.

  Lemma wps_us_high w f group c Φ :
    us_state w f c -∗
    (∀ v, ⌜val_to_Z v u32 = Some (class_limit (us_ceiling w))⌝ -∗ us_free w f -∗ Φ v) -∗
    WPs Goto (us_at_limit group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros "(Hl & Hch & Hm & Hb & Hu) Hnext".
    iApply (wps_goto _ _ _ (Return (use{IntOp u32} (Val (sf_limit f))))%E);
      first by destruct w, group. iNext.
    wps_bind. iApply (wp_read_integer with "Hl"). iIntros (v Hv) "Hl".
    iApply wps_return. iApply ("Hnext" with "[] [-]"); first done.
    by iApply (us_state_free _ _ c with "[$Hl $Hch $Hm $Hb $Hu]").
  Qed.

  (* The highest mask returns the format ceiling immediately.
     Otherwise CONTINUE leaves the cursor on the same block. *)
  Lemma wps_us_raise w f group c target s Φ :
    us_progress w c target s -> ¬uj_fits c s ->
    us_state w f c -∗
    ((∀ v, ⌜val_to_Z v u32 = Some (class_limit target)⌝ -∗ us_free w f -∗ Φ v) ∧
     (⌜(us_rank (us_next c) < us_rank c)%nat⌝ -∗ ⌜us_progress w (us_next c) target s⌝ -∗
       us_state w f (us_next c) -∗ WPs Goto (us_test group) {{ us_blocks w f, Φ }})) -∗
    WPs Goto (us_exceed group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hprogress Hhit) "(Hl & Hch & Hm & Hb & Hu) Hnext".
    iApply (wps_goto _ _ _ _ (us_exceed_lookup w f group)). iNext.
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hm"). iIntros (v Hv) "Hm".
    iApply wp_right_operand. iApply (wp_read_integer with "Hu"). iIntros (u Hu) "Hu".
    iApply (wp_int_eq _ _ _ _ _ _ Hv Hu). iNext.
    have [Hend Hretry] := us_raise _ _ _ _ Hprogress Hhit.
    destruct (decide (us_mask c = us_last_mask w)) as [Hlast|Hnot].
    - rewrite (bool_decide_eq_true_2 _ Hlast). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hnext" as "[Hnext _]". iEval (rewrite (Hend Hlast)) in "Hnext".
      by iApply (wps_us_high _ _ _ c with "[$Hl $Hch $Hm $Hb $Hu] Hnext").
    - rewrite (bool_decide_eq_false_2 _ Hnot). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      have [Hrank Hprog] := Hretry Hnot.
      have Hc : c = CompactASCII ∨ c = CompactLatin.
      { destruct Hprogress as [Ha _ _ _]. destruct w, c; simpl in *; auto; lia. }
      iDestruct "Hnext" as "[_ Hnext]".
      iApply (wps_us_more _ _ _ _ _ Hc with "[$Hl $Hch $Hm $Hb $Hu]").
      by iApply ("Hnext" with "[] []").
  Qed.
End Raise.
