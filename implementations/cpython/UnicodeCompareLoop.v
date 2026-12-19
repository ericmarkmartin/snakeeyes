From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Input UnicodeOrder
  UnicodeComparePlan UnicodeCompareFrame UnicodeCompareLabels UnicodeCompareBlocks
  UnicodeCompareSetup UnicodeCompareGuard UnicodeCompareRead UnicodeCompareStep UnicodeCompareTie.

Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* The suffixes have the same number of code points even if they
     occupy different byte lengths. Keep the endpoint allocation live
     and return both original readable fractions on every exit. *)
  Lemma wps_uo_loop e a b f k d r α β s t P Φ :
    length s = length t ->
    has_layout_loc d (it_layout (unit_type (uo_left k))) ->
    has_layout_loc r (it_layout (unit_type (uo_right k))) ->
    Forall (λ c, c ∈ unit_type (uo_left k)) s ->
    Forall (λ c, c ∈ unit_type (uo_right k)) t ->
    (P ⊢ alloc_alive_loc (source_at d (uo_left k) (length s))) ->
    uo_ready (uo_regs f k) d r (source_at d (uo_left k) (length s)) -∗
    d ↦{α} native_units (uo_left k) s -∗ r ↦{β} native_units (uo_right k) t -∗ P -∗
    (uo_empty (uo_regs f k) -∗ d ↦{α} native_units (uo_left k) s -∗
      r ↦{β} native_units (uo_right k) t -∗ P -∗
      uo_tail (uo_blocks e a b f) Φ (compare_text s t)) -∗
    WPs Goto (uo_test (uo_path k)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    revert d r t. induction s as [|c s IH]; intros d r t Hlen Hd Hr Hs Ht Hlive;
      iIntros "Hready Hs Ht HP Hnext";
      iApply (wps_goto _ _ _ _ (uo_test_lookup _ _ _ _ _)); iNext;
      iApply (wps_uo_guard _ _ _ _ _ _ _ _ _ _ _ Hlive with "Hready Hs HP");
      iIntros "Hready Hs HP".
    - destruct t; last discriminate.
      rewrite bool_decide_false; last done. iApply wps_uo_exit.
      iDestruct (uo_reset with "Hready") as "Hempty".
      by iApply ("Hnext" with "Hempty Hs Ht HP").
    - destruct t as [|h t]; first discriminate. injection Hlen as Hlen.
      apply Forall_cons in Hs as [Hc Hs]. apply Forall_cons in Ht as [Hh Ht].
      rewrite bool_decide_true; last by rewrite /character_count length_cons; lia.
      iApply (wps_goto _ _ _ _ (uo_read_lookup _ _ _ _ _)). iNext.
      iEval (rewrite uo_cons) in "Hs". iEval (rewrite uo_cons) in "Ht".
      iEval (rewrite !uo_cons) in "Hnext".
      iDestruct "Hs" as "[Hc Hs]". iDestruct "Ht" as "[Hh Ht]".
      iApply (wps_uo_get _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hc Hr Hh with "Hready Hc Hh").
      iIntros "Hcursors Hwords Hc Hh".
      destruct (bool_decide (c ≠ h)) eqn:Hne.
      + apply bool_decide_eq_true_1 in Hne.
        iEval (rewrite (uo_score_char _ _ _ _ Hne) uo_scored) in "Hnext".
        iApply (wps_goto _ _ _ _ (uo_mismatch_lookup _ _ _ _ _)). iNext.
        iApply (wps_uo_mismatch with "Hwords"). iIntros "Hwords".
        iDestruct (uo_clear with "Hcursors Hwords") as "Hready".
        iDestruct (uo_reset with "Hready") as "Hempty".
        by iApply ("Hnext" with "Hempty [$Hc $Hs] [$Hh $Ht] HP").
      + apply bool_decide_eq_false_1 in Hne. have -> : c = h by lia.
        iEval (rewrite uo_same_char) in "Hnext".
        iDestruct (uo_clear with "Hcursors Hwords") as "Hready".
        iDestruct (heap_mapsto_loc_in_bounds_0 with "Hs") as "#Hleft".
        iDestruct (heap_mapsto_loc_in_bounds_0 with "Ht") as "#Hright".
        iApply (wps_uo_next with "Hleft Hright Hready"). iIntros "Hready".
        have Heq : source_at (source_at d (uo_left k) 1) (uo_left k) (length s) =
            source_at d (uo_left k) (length (h :: s)) by rewrite source_at_add.
        iEval (rewrite -Heq) in "Hready".
        iApply (IH (source_at d _ 1) (source_at r _ 1) t Hlen
          (source_at_alignment _ _ 1 Hd) (source_at_alignment _ _ 1 Hr)
          Hs Ht ltac:(by rewrite Heq) with "Hready Hs Ht HP").
        iIntros "Hempty Hs Ht HP". by iApply ("Hnext" with "Hempty [$Hc $Hs] [$Hh $Ht] HP").
  Qed.
End Loop.
