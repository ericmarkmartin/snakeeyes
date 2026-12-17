From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeClass UnicodeMaximum
  UnicodeUnit UCS4Input UCS4Step UCS4Mask UCS4Loops FromWideClass UnicodeUnitPeak
  UnicodeScanClass UnicodeScanWindow UnicodeScanFrame UnicodeScanLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Loops.
  Context `{!refinedcG Σ}.
  Variable w : us_format.
  Variable f : us_frame.
  Local Notation width := (us_width w).

  Lemma wps_us_return c target Φ :
    us_progress w c target [] ->
    us_state w f c -∗
    (∀ v, ⌜val_to_Z v u32 = Some (class_limit target)⌝ -∗ us_free w f -∗ Φ v) -∗
    WPs Goto "#6" {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hprogress) "(Hl & Hch & Hm & Hb & Hu) Hnext".
    iApply (wps_goto _ _ _ (Return (use{IntOp u32} (Val (sf_char f))))%E); first by destruct w.
    iNext. wps_bind. iApply (wp_read_integer with "Hch"). iIntros (v Hv) "Hch".
    iApply wps_return. iApply ("Hnext" with "[] [-]").
    - iPureIntro. by rewrite -(us_finished _ _ _ Hprogress).
    - by iApply (us_state_free _ _ c with "[$Hl $Hch $Hm $Hb $Hu]").
  Qed.

  Lemma wps_us_loops d q s Φ :
    0 < character_count s -> uu_native width s ->
    has_layout_loc d (it_layout (unit_type width)) ->
    pointer_word (sf_p f) d -∗ pointer_word (sf_end f) (source_at d width (length s)) -∗
    pointer_word (sf_until f) (source_at d width (unrolled (length s))) -∗
    us_state w f CompactASCII -∗ d ↦{q} native_units width s -∗
    (∀ v, ⌜val_to_Z v u32 = Some (class_limit (fw_class s))⌝ -∗
      sf_p f ↦|void*| -∗ sf_end f ↦|void*| -∗ sf_until f ↦|void*| -∗
      us_free w f -∗ d ↦{q} native_units width s -∗ Φ v) -∗
    WPs Goto "#1" {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hn Hvalid Hd) "Hp He Hz Hstate Hraw Hnext".
    iPoseProof (us_window_span d q width s Hn) as "#Hwindow".
    have Hstart := us_initial _ _ Hvalid.
    destruct (round_split width s (proj2 Hvalid)) as [xs [ys [-> [Hround [Hx Hy]]]]].
    have Hgroups : length xs = ((length (xs ++ ys) / 4) * step_units true)%nat by done.
    have Hscalar : length ys = (length ys * step_units false)%nat by rewrite /step_units Nat.mul_1_r.
    iEval (rewrite -Hround) in "Hz".
    iEval (rewrite length_app -source_at_add) in "He".
    iPoseProof (us_prefix with "Hwindow") as "#Hfirst".
    iPoseProof (us_suffix with "Hwindow") as "#Hlast".
    iApply (wps_us_loop w f true (fw_class (xs ++ ys)) ys _ _ _ _ _ _
      Hgroups Hstart Hd Hx with "Hfirst Hp Hz Hstate Hraw"). iSplit.
    - iIntros (c Hprogress) "Hp Hz Hstate Hraw". iDestruct (forget_word with "Hz") as "Hz".
      iApply (wps_goto _ _ _ (Goto "#4")); first by destruct w. iNext.
      have Htail : us_progress w c (fw_class (xs ++ ys)) (ys ++ []) by rewrite app_nil_r.
      iApply (wps_us_loop w f false (fw_class (xs ++ ys)) [] _ _ _ _ _ _
        Hscalar Htail (source_at_alignment _ _ _ Hd) Hy with "Hlast Hp He Hstate Hraw"). iSplit.
      + iIntros (k Hdone) "Hp He Hstate Hraw".
        iDestruct (forget_word with "Hp") as "Hp". iDestruct (forget_word with "He") as "He".
        iApply (wps_us_return _ _ _ Hdone with "Hstate"). iIntros (v Hv) "Hfree".
        by iApply ("Hnext" with "[] Hp He Hz Hfree Hraw").
      + iIntros (v Hv) "Hp He Hfree Hraw". iDestruct (forget_word with "He") as "He".
        by iApply ("Hnext" with "[] Hp He Hz Hfree Hraw").
    - iIntros (v Hv) "Hp Hz Hfree Hraw".
      iDestruct (forget_word with "Hz") as "Hz". iDestruct (forget_word with "He") as "He".
      by iApply ("Hnext" with "[] Hp He Hz Hfree Hraw").
  Qed.
End Loops.
