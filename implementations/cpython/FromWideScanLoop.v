From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Room
  FromWideWord FromWideLoad FromWideLimit FromWideScanFrame FromWideScanStep FromWideScanBranch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition mf_status (bad : option Z) := i2v (match bad with Some _ => -1 | None => 0 end) i32.

Section ScanLoop.
  Context `{!refinedcG Σ}.

  Definition fw_checked e (bad : option Z) (K : iProp Σ) :=
    match bad with Some c => fw_range e c K | None => K end.

  Lemma fw_checked_wand e bad P Q :
    fw_checked e bad P -∗ (P -∗ Q) -∗ fw_checked e bad Q.
  Proof.
    destruct bad as [c|]; last by iIntros "HP Hnext"; iApply "Hnext".
    iIntros "(%cls & Hsym & Hreport) Hnext". iExists cls. iFrame "Hsym".
    iIntros "Hsym" (v Hv). iApply (wp_wand with "(Hreport Hsym [//])"). by iIntros (r).
  Qed.

  Definition mf_idle f :=
    (mf_iter f ↦|void*| ∗ mf_end f ↦|void*| ∗ mf_peak f ↦|void*| ∗ mf_ch f ↦|it_layout u32|)%I.

  Lemma mf_restore f p limit m :
    pointer_word (mf_iter f) p -∗ pointer_word (mf_end f) limit -∗
    pointer_word (mf_peak f) m -∗ mf_ch f ↦|it_layout u32| -∗ mf_idle f.
  Proof.
    iIntros "Hi He Hm Hch". iDestruct (forget_word with "Hi") as "Hi".
    iDestruct (forget_word with "He") as "He". iDestruct (forget_word with "Hm") as "Hm".
    by iFrame.
  Qed.

  Lemma wps_mf_loop e r f p q s m k P Φ :
    fw_live P p -> has_layout_loc p (it_layout i32) ->
    Forall (readable r) s -> codepoint k ->
    P -∗ p ↦{q} units Wide s -∗
    pointer_word (mf_iter f) p -∗ pointer_word (mf_end f) (ucs_advance p (length s)) -∗
    pointer_word (mf_peak f) m -∗ mf_ch f ↦|it_layout u32| -∗ integer_field m u32 k -∗
    fw_checked e (wide_first_bad s)
      (P -∗ p ↦{q} units Wide s -∗ mf_idle f -∗ integer_field m u32 (wide_last k s) -∗
        mf_post f Φ (mf_status (wide_first_bad s))) -∗
    WPs Goto "#1" {{ mf_blocks e r f, mf_post f Φ }}.
  Proof.
    revert p k. induction s as [|c s IH]; intros p k Hlive Hp Hfit Hk;
      iIntros "HP Hsrc Hi He Hm Hch Hval Hnext".
    all: iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hb".
    all: iDestruct (fw_bounds _ _ _ _ (Nat.le_refl _) with "Hsrc") as "#Hend".
    all: iApply (wps_goto _ _ _ (if{IntOp i32, None}:
        (use{PtrOp} (Val (mf_iter f))) <{PtrOp,PtrOp,i32} (use{PtrOp} (Val (mf_end f)))
        then Goto "#2" else Goto "#3")%E); [by destruct r|iNext].
    all: wps_bind; iApply (wp_fw_less _ _ _ _ _ _ Hlive with "Hb Hend HP Hi He"); iIntros "HP Hi He".
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Return (i2v 0 i32))); first by destruct r. iNext.
      iApply wps_return. rewrite (wide_last_empty k (proj1 Hk)).
      iApply ("Hnext" with "HP Hsrc [-Hval] Hval"). by iApply (mf_restore with "Hi He Hm Hch").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      inversion Hfit as [|? ? Hc Hrest]; subst.
      iEval (rewrite fw_split) in "Hsrc". iDestruct "Hsrc" as "[Hc Hsrc]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Htail".
      iApply (wps_mf_read _ _ _ _ _ _ _ _ _ Hp Hc with "Htail Hi Hc Hch Hm Hval").
      iIntros "Hi Hc Hch Hm Hval".
      iApply (wps_mf_peak _ _ _ _ _ _ _ (proj1 Hc) Hk with "Hch Hm Hval").
      iIntros "Hch Hm Hval".
      destruct (is_codepoint c) eqn:Hok.
      + have Hvalid := proj1 (as_word_codepoint c) Hok.
        iEval (rewrite (as_word_identity c Hvalid)) in "Hval".
        iDestruct (forget_integer with "Hch") as "Hch".
        have Hmax : codepoint (Z.max k c) by unfold codepoint in *; lia.
        have Hend : ucs_advance p (length (c :: s)) = ucs_advance (ucs_advance p 1) (length s)
          by rewrite ucs_advance_add.
        iEval (rewrite Hend) in "He".
        iApply (IH _ _ (fw_live_next _ _ 1 Hlive) (ucs_alignment _ _ Hp) Hrest Hmax
          with "HP Hsrc Hi He Hm Hch Hval").
        iEval (rewrite (wide_last_more _ _ _ Hok)) in "Hnext".
        iApply (fw_checked_wand with "Hnext"). iIntros "Hcontinue HP Hsrc Hidle Hval".
        iApply ("Hcontinue" with "HP [Hc Hsrc] Hidle Hval"). rewrite heap_mapsto_app i2v_length. by iFrame.
      + have Hbad : wide_first_bad (c :: s) = Some c by rewrite /= Hok.
        have Hgt : 1114111 < as_word c.
        { have Hiff := as_word_valid _ (proj1 Hc). rewrite -as_word_codepoint Hok in Hiff.
          destruct (decide (as_word c ≤ 1114111)) as [Hrange|]; last lia. by apply Hiff in Hrange. }
        iEval (rewrite /wide_last Hbad) in "Hnext".
        iEval (rewrite (Z.max_r k (as_word c) ltac:(destruct Hk; lia))) in "Hval".
        iApply (wps_mf_raise with "Hch"). iApply (fw_checked_wand e (Some c) with "Hnext").
        iIntros "Hfinish Hch". iApply ("Hfinish" with "HP [Hc Hsrc] [-Hval] Hval").
        * rewrite heap_mapsto_app i2v_length. by iFrame.
        * by iApply (mf_restore with "Hi He Hm Hch").
  Qed.
End ScanLoop.
