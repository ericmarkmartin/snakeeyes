From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UCS4Input UCS4Step UnicodeOrder
  UnicodeComparePlan UnicodeCompareFrame UnicodeCompareLabels UnicodeCompareBlocks
  UnicodeCompareSetup UnicodeCompareRead UnicodeCompareTie.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Step.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma uo_cons d α width x s :
    d ↦{α} native_units width (x :: s) ⊣⊢
    uo_unit_at d α width x ∗ source_at d width 1 ↦{α} native_units width s.
  Proof.
    change (d ↦{α} native_units width ([x] ++ s) ⊣⊢
      uo_unit_at d α width x ∗ source_at d width 1 ↦{α} native_units width s).
    rewrite native_split /uo_unit_at.
    by rewrite /native_units /= app_nil_r.
  Qed.

  Lemma uo_scored Q Φ x y : uo_tail Q Φ (uo_score x y) = Φ (i2v (uo_score x y) i32).
  Proof. rewrite /uo_tail /uo_score. by destruct (bool_decide (x < y)). Qed.

  Lemma wps_uo_exit e a b f k Φ :
    WPs Goto "#1" {{ uo_blocks e a b f, Φ }} -∗
    WPs Goto (uo_exit (uo_path k)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros "Hnext". iApply (wps_goto _ _ _ _ (uo_exit_lookup _ _ _ _ _)). iNext.
    iApply (wps_goto _ _ _ _ (uo_guard_lookup _ _ _ _ _)). iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ _ (uo_leave_lookup _ _ _ _ _)). iNext.
    iApply (wps_goto _ _ _ _ (uo_join_lookup _ _ _ _ _)). by iNext.
  Qed.

  (* Both pointers advance by one element, potentially by different
     numbers of bytes. The next address may be one past the prefix. *)
  Lemma wps_uo_next e a b f k d r z Φ :
    loc_in_bounds (source_at d (uo_left k) 1) 0 -∗
    loc_in_bounds (source_at r (uo_right k) 1) 0 -∗
    uo_ready (uo_regs f k) d r z -∗
    (uo_ready (uo_regs f k) (source_at d (uo_left k) 1) (source_at r (uo_right k) 1) z -∗
      WPs Goto (uo_test (uo_path k)) {{ uo_blocks e a b f, Φ }}) -∗
    WPs Goto (uo_next (uo_path k)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros "#Hx #Hy ((Hd & Hr & Hz) & Hwords) Hnext".
    iApply (wps_goto _ _ _ _ (uo_next_lookup _ _ _ _ _)). iNext.
    iApply (wps_goto _ _ _ _ (uo_move_lookup _ _ _ _ _)). iNext.
    rewrite /uo_move.
    iApply (wps_ucs_move _ _ _ 1 _ _ _ ltac:(done) with "Hx Hd"). iIntros "Hd".
    iApply (wps_ucs_move _ _ _ 1 _ _ _ ltac:(done) with "Hy Hr"). iIntros "Hr".
    iApply (wps_goto _ _ _ _ (uo_again_lookup _ _ _ _ _)). iNext.
    iApply "Hnext". by iFrame.
  Qed.
End Step.
