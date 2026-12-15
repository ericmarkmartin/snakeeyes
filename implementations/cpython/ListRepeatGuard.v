From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe MemoryLimit Payload ListCells ListRepeatSlot IndexedFrame ListRepeatCode ListRepeatChecks
  ReserveCells ContainerCode ListRepeatFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Guard.
  Context `{!refinedcG Σ}.

  Definition repeat_growth l p len n Φ :=
    (∀ f, repetition_start f p len n -∗
      WPs Goto "#3" {{ repetition_blocks l f, repetition_post l f p Φ }})%I.

  Definition repeat_larger l p len n Φ :=
    if decide (len*n > max_int i64)
    then (WP Call (Val (rl_oom l)) [] {{ _, Φ (val_of_loc NULL_loc) }})%I
    else repeat_growth l p len n Φ.

  Lemma wps_repeat_overflow l f p len n Φ :
    1 < n -> repetition_start f p len n -∗ repeat_larger l p len n Φ -∗
    WPs Goto "#2" {{ repetition_blocks l f, repetition_post l f p Φ }}.
  Proof.
    iIntros (Hn) "(Ha & Hb & Hi & Hrest) Hnext".
    repetition_jump. wps_bind.
    iApply (wp_repeat_limit _ _ _ _ _ Hn with "Hi Hb"). iIntros "Hi Hb".
    rewrite /repeat_larger. destruct (decide (len*n > max_int i64)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      repetition_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (v) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return.
      iApply (repetition_close _ _ _ len n with "[$Ha $Hb $Hi $Hrest]"). iLeft. by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      repetition_jump. by iApply ("Hnext" with "[$Ha $Hb $Hi $Hrest]").
  Qed.

  Definition repeat_change l p len n Φ :=
    if decide (n < 1)
    then (WP call_ptr (rl_clear l) p {{ _, repeat_success l p Φ }})%I
    else repeat_larger l p len n Φ.

  Lemma wps_repeat_change l f p len n Φ :
    n ≠ 1 -> repetition_start f p len n -∗ repeat_change l p len n Φ -∗
    WPs Goto "#1" {{ repetition_blocks l f, repetition_post l f p Φ }}.
  Proof.
    iIntros (Hn) "(Ha & Hb & Hrest) Hnext". iDestruct "Hb" as (v [Hb Hv]) "Hb".
    repetition_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ n 1); [done|done|]. iNext.
    rewrite /repeat_change. destruct (decide (n < 1)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      repetition_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iDestruct "Ha" as "[%Ha Ha]".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "Hnew".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iApply (repetition_close _ _ _ len n with "[Ha Hb Hrest]").
      { iFrame "Hrest". iSplitL "Ha"; first by iFrame. iExists v. by iFrame. }
      iRight. by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      repetition_jump. iApply (wps_repeat_overflow _ _ _ _ n _ ltac:(lia)
        with "[Ha Hb Hrest] Hnext"). iFrame "Ha Hrest". iExists v. by iFrame.
  Qed.

  Definition repeat_service l p len n Φ :=
    if decide (len = 0 ∨ n = 1) then repeat_success l p Φ else repeat_change l p len n Φ.

  Theorem wp_repeat_locked l size p iv len n Φ :
    val_to_Z iv i64 = Some n -> repeat_checks l size -∗ list_size_cell p len -∗
    (list_size_cell p len -∗ repeat_service l p len n Φ) -∗
    WP call_index (rl_locked l) p iv {{ repeat_status l p Φ }}.
  Proof.
    iIntros (Hi) "Hentries Hlen Hnext".
    iApply (wp_repeat_start _ _ _ _ _ _ _ Hi with "Hentries Hlen").
    iIntros (f) "Hlen (Ha & Hb & Hin & Hrest)".
    iSpecialize ("Hnext" with "Hlen").
    iPoseProof (read_repeat_unchanged (rr_input f) (rr_count f) len n) as "#Htest".
    wps_bind. iApply ("Htest" with "[$Hin $Hb]"). iIntros (v Hv) "[Hin Hb]".
    rewrite /repeat_service. destruct (decide (len = 0 ∨ n = 1)).
    - rewrite bool_decide_true in Hv; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. repetition_jump.
      iApply wps_return. iApply (repetition_close _ _ _ len n with "[$Ha $Hb $Hin $Hrest]").
      iRight. by iFrame.
    - rewrite bool_decide_false in Hv; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. repetition_jump.
      iApply (wps_repeat_change _ _ _ _ n _ ltac:(tauto)
        with "[$Ha $Hb $Hin $Hrest] Hnext").
  Qed.
End Guard.
