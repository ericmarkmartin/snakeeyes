From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Step UCS4Branch UCS4Loop FromWideWord FromWideLoad FromWideLimit FromWideScanFrame
  FromWideFrame FromWideClass FromWideRoom FromWideStep FromWideBranch.

Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Variable e : from_wide_env.
  Variable r : wide_read.
  Variable f : from_frame.
  Variables byte group : bool.
  Let width := narrow_width byte.
  Let a := fw_slots f byte.

  (* Both comparisons allow a one-past limit. Keep a loan on the
     original range throughout the unrolled and scalar loops, including
     the last comparison when no source bytes remain in this chunk. *)
  Lemma wps_fw_loop k p d q s (P : iProp Σ) Φ :
    length s = (k * step_units group)%nat -> fw_live P p ->
    has_layout_loc p (it_layout i32) -> Forall (fw_fit width) s ->
    pointer_word (cv_iter a) p -∗ pointer_word (cv_out a) d -∗
    pointer_word (loop_limit a group) (ucs_advance p (length s)) -∗
    P -∗ p ↦{q} units Wide s -∗ native_room d width (length s) -∗
    (pointer_word (cv_iter a) (ucs_advance p (length s)) -∗
     pointer_word (cv_out a) (source_at d width (length s)) -∗
     pointer_word (loop_limit a group) (ucs_advance p (length s)) -∗
     P -∗ p ↦{q} units Wide s -∗ d ↦ native_units width s -∗
     WPs Goto (fw_exit byte group) {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto (fw_test byte group) {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    induction k as [|k IH] in d, p, s |- *.
    all: iIntros (Hsize Hlive Hp Hfit) "Hi Ho Hz HP Hsrc Hdst Hnext".
    all: iApply (wps_goto _ _ _ _ (fw_test_lookup e r f byte group)); iNext.
    all: iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hstart".
    all: iDestruct (fw_bounds _ _ _ _ (Nat.le_refl _) with "Hsrc") as "#Hend".
    all: rewrite /fw_compare; wps_bind.
    all: iApply (wp_fw_less _ _ _ _ _ _ Hlive with "Hstart Hend HP Hi Hz"); iIntros "HP Hi Hz".
    - change (length s = 0%nat) in Hsize. apply nil_length_inv in Hsize. subst s.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      change (length ([] : text)) with 0%nat. rewrite source_at_zero ucs_advance_zero.
      iApply ("Hnext" with "Hi Ho Hz HP Hsrc"). by iApply native_room_empty.
    - have Hpos : (0 < length s)%nat.
      { rewrite Hsize. destruct group; cbn [step_units]; lia. }
      rewrite (bool_decide_true (0 < length s)%nat); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ _ (fw_step_lookup e r f byte group)); iNext.
      destruct (convert_prefix _ group s k Hsize Hfit)
        as [block [rest [-> [Hblock [Hrest [Hfitblock Hfitrest]]]]]].
      rewrite length_app -source_at_add -ucs_advance_add.
      iEval (rewrite wide_split) in "Hsrc". iDestruct "Hsrc" as "[Hpart Hsrc]".
      iEval (rewrite native_rooms) in "Hdst". iDestruct "Hdst" as "[Hcell Hdst]".
      iApply (wps_fw_step _ _ _ _ _ _ _ _ _ _ Hblock Hp Hfitblock with "Hi Ho Hpart Hcell").
      iIntros "Hi Ho Hpart Hcell".
      iApply (IH _ _ _ Hrest (fw_live_next _ _ _ Hlive) (ucs_alignment _ _ Hp) Hfitrest
        with "Hi Ho Hz HP Hsrc Hdst").
      iIntros "Hi Ho Hz HP Hsrc Hdst".
      iApply ("Hnext" with "Hi Ho Hz HP [Hpart Hsrc] [Hcell Hdst]").
      + rewrite wide_split. by iFrame.
      + rewrite native_split. by iFrame.
  Qed.
End Loop.
