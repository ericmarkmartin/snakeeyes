From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells UnicodeClass UnicodeMaximum UnicodeJoinText
  UnicodeUnit UCS4Input UCS4Step UCS4Loop UnicodeScanClass UnicodeScanWindow UnicodeScanFrame
  UnicodeScanTest UnicodeScanStep UnicodeScanAdvance UnicodeScanRaise.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Variable w : us_format.
  Variable f : us_frame.
  Variable group : bool.
  Variable target : storage_class.
  Variable tail : text.
  Variable R : iProp Σ.
  Variable Φ : val -> iProp Σ.
  Local Notation width := (us_width w).
  Local Notation bound := (us_bound f group).

  (* Either the scanner reaches its upper bound with the current
     class, or it returns immediately after selecting the ceiling. *)
  Definition us_continue z :=
    ((∀ c, ⌜us_progress w c target tail⌝ -∗ pointer_word (sf_p f) z -∗
      pointer_word bound z -∗ us_state w f c -∗ R -∗
      WPs Goto (us_exit group) {{ us_blocks w f, Φ }}) ∧
     (∀ v, ⌜val_to_Z v u32 = Some (class_limit target)⌝ -∗ sf_p f ↦|void*| -∗
      pointer_word bound z -∗ us_free w f -∗ R -∗ Φ v))%I.

  (* Each successful test consumes a group. A retry consumes no
     input but strictly decreases the number of remaining masks. *)
  Lemma wps_us_bounded fuel k d s c :
    (length s + us_rank c < fuel)%nat -> length s = (k * step_units group)%nat ->
    us_progress w c target (s ++ tail) ->
    has_layout_loc d (it_layout (unit_type width)) ->
    Forall (λ a, a ∈ unit_type width) s ->
    us_window d width s R -∗ pointer_word (sf_p f) d -∗
    pointer_word bound (source_at d width (length s)) -∗ us_state w f c -∗ R -∗
    us_continue (source_at d width (length s)) -∗
    WPs Goto (us_test group) {{ us_blocks w f, Φ }}.
  Proof.
    induction fuel as [|fuel IH] in k, d, s, c |- *; first by intros; lia.
    iIntros (Hfuel Hsize Hprogress Hd Hfit) "#Hwindow Hp Hz Hstate HR Hnext".
    iApply (wps_us_test with "Hwindow Hp Hz HR"). iIntros "Hp Hz HR".
    destruct k as [|k].
    - change (length s = 0%nat) in Hsize. apply nil_length_inv in Hsize. subst s.
      change (length ([] : text)) with 0%nat. rewrite source_at_zero.
      iDestruct "Hnext" as "[Hnext _]". by iApply ("Hnext" with "[] Hp Hz Hstate HR").
    - have Hstep : (0 < step_units group)%nat by destruct group; simpl; lia.
      have Hpos : 0 < character_count s by rewrite /character_count; lia.
      rewrite (bool_decide_eq_true_2 _ Hpos).
      destruct (ucs_prefix width group s k Hsize Hfit)
        as [block [rest [-> (Hblock & Hrest & Hfits & Htail)]]].
      iPoseProof (us_prefix with "Hwindow") as "#Hblock".
      have Hcur : c ≠ CompactWide.
      { destruct Hprogress as [Ha _ _ _]. destruct w, c; simpl in *; auto; lia. }
      iApply (wps_us_step _ _ _ _ _ _ _ _ Hcur Hblock Hd Hfits with "Hblock Hp Hstate HR").
      iIntros "Hp Hstate HR". rewrite /us_after.
      destruct (decide (uj_fits c block)) as [Hpass|Hbad].
      + iApply (wps_us_move _ _ _ _ _ _ _ Hblock with "Hblock Hp HR").
        iIntros "Hp HR". iPoseProof (us_suffix with "Hwindow") as "#Hrest".
        have Hshift : source_at d width (length (block ++ rest)) =
            source_at (source_at d width (length block)) width (length rest).
        { by rewrite source_at_add length_app. }
        iEval (rewrite Hshift) in "Hz". iEval (rewrite Hshift) in "Hnext".
        rewrite -app_assoc in Hprogress.
        iApply (IH k _ rest c ltac:(rewrite length_app in Hfuel; lia) Hrest (us_advance _ _ _ _ _ Hprogress Hpass)
          (source_at_alignment _ _ _ Hd) Htail with "Hrest Hp Hz Hstate HR Hnext").
      + have Hhit : ¬uj_fits c ((block ++ rest) ++ tail).
        { intros H. apply Forall_app in H as [H _]. apply Forall_app in H as [H _]. contradiction. }
        iApply (wps_us_raise _ _ _ _ _ _ _ Hprogress Hhit with "Hstate"). iSplit.
        * iIntros (v Hv) "Hfree". iDestruct "Hnext" as "[_ Hnext]".
          iDestruct (forget_word with "Hp") as "Hp".
          by iApply ("Hnext" with "[] Hp Hz Hfree HR").
        * iIntros (Hrank Hagain) "Hstate".
          by iApply (IH (S k) d (block ++ rest) (us_next c) ltac:(lia) Hsize Hagain Hd Hfit
            with "Hwindow Hp Hz Hstate HR Hnext").
  Qed.

  Lemma wps_us_loop k d s c :
    length s = (k * step_units group)%nat -> us_progress w c target (s ++ tail) ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ a, a ∈ unit_type width) s ->
    us_window d width s R -∗ pointer_word (sf_p f) d -∗
    pointer_word bound (source_at d width (length s)) -∗ us_state w f c -∗ R -∗
    us_continue (source_at d width (length s)) -∗
    WPs Goto (us_test group) {{ us_blocks w f, Φ }}.
  Proof. apply (wps_us_bounded (S (length s + us_rank c)) k d s c). lia. Qed.
End Loop.
