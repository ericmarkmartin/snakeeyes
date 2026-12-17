From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeClass UnicodeUnit
  UCS4Step UnicodeScanClass UnicodeScanBits UnicodeScanRead UnicodeScanGroup
  UnicodeScanWindow UnicodeScanFrame UnicodeScanTest.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition us_step_stmt w f (group : bool) :=
  let it := unit_type (us_width w) in
  if group then
    (Val (sf_bits f) <-{IntOp it} us_group w (sf_p f);
      us_mask_stmt w f true (use{IntOp it} (Val (sf_bits f))))%E
  else us_mask_stmt w f false (us_load (sf_p f) (us_width w) 0).

Lemma us_step_lookup w f group :
  us_blocks w f !! us_step group = Some (us_step_stmt w f group).
Proof. by destruct w, group. Qed.

Section Step.
  Context `{!refinedcG Σ}.

  Lemma wps_us_step w f group c d block R Φ :
    c ≠ CompactWide -> length block = step_units group ->
    has_layout_loc d (it_layout (unit_type (us_width w))) ->
    Forall (λ x, x ∈ unit_type (us_width w)) block ->
    us_window d (us_width w) block R -∗ pointer_word (sf_p f) d -∗ us_state w f c -∗ R -∗
    (pointer_word (sf_p f) d -∗ us_state w f c -∗ R -∗
      WPs Goto (us_after group c block) {{ us_blocks w f, Φ }}) -∗
    WPs Goto (us_step group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hc Hsize Hd Hfit) "#Hwindow Hp (Hl & Hch & Hm & Hb & Hu) HR Hnext".
    iApply (wps_goto _ _ _ _ (us_step_lookup w f group)). iNext.
    destruct group.
    - rewrite /us_step_stmt. wps_bind.
      iPoseProof (read_us_group w (sf_p f) d block R Hsize Hd Hfit with "Hwindow") as "#Hread".
      iApply ("Hread" with "[$Hp $HR]"). iIntros (v Hv) "[Hp HR]".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hb"). iIntros "Hb".
      iApply (wps_us_mask _ _ _ _ _ _ _ _ _ Hc Hfit with "[] Hm Hb"); first by iApply read_us_register.
      iIntros "Hm Hb". iDestruct (forget_integer with "Hb") as "Hb".
      by iApply ("Hnext" with "Hp [$Hl $Hch $Hm $Hb $Hu] HR").
    - change (length block = 1%nat) in Hsize. destruct block as [|x [|? ?]]; try discriminate.
      have Hx : x ∈ unit_type (us_width w) by inversion Hfit.
      iApply (wps_us_mask w f false _ _ [x] (pointer_word (sf_p f) d ∗ R)%I _ _ Hc Hfit
        with "[] Hm [$Hp $HR]").
      { rewrite us_bits_one. by iApply (read_us_load _ _ _ 0 x [x] _ ltac:(done) ltac:(done)
          Hd Hx with "Hwindow"). }
      iIntros "Hm [Hp HR]". by iApply ("Hnext" with "Hp [$Hl $Hch $Hm $Hb $Hu] HR").
  Qed.
End Step.
