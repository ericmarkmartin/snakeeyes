From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Input UnicodeComparePlan UnicodeCompareFrame
  UnicodeCompareSwitch UnicodeCompareInit UnicodeCompareTie UnicodeCompareLabels UnicodeCompareBlocks
  UnicodeCompareSetup UnicodeCompareLoop.

Local Open Scope Z_scope.

Definition uo_native d x s :=
  has_layout_loc d (it_layout (unit_type x)) ∧ valid_text s ∧ Forall (λ c, c ∈ unit_type x) s.

Lemma uo_native_take d x s len : uo_native d x s -> uo_native d x (take len s).
Proof.
  intros [Hd [Hs Hfit]]. split; first done. split; by apply Forall_take.
Qed.

Section Inline.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_uo_inline e a b f k d r α β s t P Φ :
    length s = length t ->
    uo_native d (uo_left k) s -> uo_native r (uo_right k) t ->
    (P ⊢ alloc_alive_loc (source_at d (uo_left k) (length s))) ->
    uo_spans f d r (character_count s) -∗ uo_free f (UOLoop k) -∗
    d ↦{α} native_units (uo_left k) s -∗ r ↦{β} native_units (uo_right k) t -∗ P -∗
    (uo_spans f d r (character_count s) -∗ uo_free f (UOLoop k) -∗
      d ↦{α} native_units (uo_left k) s -∗ r ↦{β} native_units (uo_right k) t -∗ P -∗
      uo_tail (uo_blocks e a b f) Φ (compare_text s t)) -∗
    WPs Goto (uo_entry (UOLoop k)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hlen [Hd [_ Hs]] [Hr [_ Ht]] Hlive) "Hspan Hslots Hs Ht HP Hnext".
    iApply (wps_goto _ _ _ _ (uo_begin_lookup _ _ _ _ k)). iNext.
    iApply (wps_goto _ _ _ _ (uo_setup_lookup _ _ _ _ _)). iNext.
    iDestruct (source_end_bounds with "Hs") as "#Hend".
    iEval (rewrite uo_bank) in "Hslots".
    iApply (wps_uo_setup with "Hend Hspan Hslots"). iIntros "Hspan Hready".
    iApply (wps_uo_loop _ _ _ _ _ _ _ _ _ _ _ _ _ Hlen Hd Hr Hs Ht Hlive
      with "Hready Hs Ht HP").
    iIntros "Hfree Hs Ht HP". iApply ("Hnext" with "Hspan [Hfree] Hs Ht HP").
    by rewrite uo_bank.
  Qed.
End Inline.
