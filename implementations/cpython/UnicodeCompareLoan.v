From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Input UnicodeComparePlan UnicodeCompareCase
  UnicodeCompareFrame UnicodeCompareSwitch UnicodeCompareInit UnicodeCompareInline UnicodeCompareTie.

Section Loan.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (Φ : val -> iProp Σ).

  Definition uo_loan d r x y s t P :=
    (P -∗ ∃ α β R, ⌜uo_live (uo_select x y) d R⌝ ∗
      d ↦{α} native_units x s ∗ r ↦{β} native_units y t ∗ R ∗
      (d ↦{α} native_units x s -∗ r ↦{β} native_units y t -∗ R -∗ P))%I.

  Lemma uo_live_frame arm d P R : uo_live arm d P -> uo_live arm d (P ∗ R).
  Proof.
    destruct arm; try done. intros Hlive. iIntros "[HP _]". by iApply Hlive.
  Qed.

  Lemma uo_split d α x s len :
    d ↦{α} native_units x s ⊣⊢ d ↦{α} native_units x (take len s) ∗
      source_at d x (length (take len s)) ↦{α} native_units x (drop len s).
  Proof. by rewrite -{1}(take_drop len s) native_split. Qed.

  (* Only a prefix of the longer string is compared. The unused
     suffixes and the liveness witness travel together until return. *)
  Lemma uo_prefix_loan d r x y s t P len :
    uo_loan d r x y s t P -∗ uo_loan d r x y (take len s) (take len t) P.
  Proof.
    iIntros "Hloan HP". iDestruct ("Hloan" with "HP") as (α β R Hlive) "(Hs & Ht & HR & Hback)".
    iEval (rewrite (uo_split d α x s len)) in "Hs".
    iEval (rewrite (uo_split r β y t len)) in "Ht".
    iDestruct "Hs" as "[Hs Hleft]". iDestruct "Ht" as "[Ht Hright]".
    iExists α, β, (R ∗ source_at d x (length (take len s)) ↦{α} native_units x (drop len s) ∗
      source_at r y (length (take len t)) ↦{β} native_units y (drop len t))%I.
    iSplit; first by iPureIntro; apply uo_live_frame.
    iFrame "Hs Ht HR Hleft Hright". iIntros "Hs Ht (HR & Hleft & Hright)".
    iApply ("Hback" with "[Hs Hleft] [Ht Hright] HR").
    - rewrite (uo_split d α x s len). by iFrame.
    - rewrite (uo_split r β y t len). by iFrame.
  Qed.

  Lemma wps_uo_selected e a b f x y d r s t P Φ :
    length s = length t -> uo_native d x s -> uo_native r y t ->
    uo_support e (uo_select x y) -∗ uo_loan d r x y s t P -∗
    uo_spans f d r (character_count s) -∗ uo_pool f -∗ P -∗
    (uo_spans f d r (character_count s) -∗ uo_pool f -∗ P -∗
      uo_tail (uo_blocks e a b f) Φ (compare_text s t)) -∗
    WPs Goto (uo_entry (uo_select x y)) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hlen Hs Ht) "Hlib Hloan Hspan Hpool HP Hnext".
    iDestruct ("Hloan" with "HP") as (α β R Hlive) "(Hs & Ht & HR & Hback)".
    iDestruct (uo_pick f (uo_select x y) with "Hpool") as "[Hfree Hclose]".
    have [Hx Hy] := uo_selection x y.
    iApply (wps_uo_case e a b f (uo_select x y) d r α β s t R Φ Hlen
      ltac:(by rewrite Hx) ltac:(by rewrite Hy) Hlive with "Hlib Hspan Hfree [Hs] [Ht] HR").
    - by rewrite Hx.
    - by rewrite Hy.
    - iIntros "Hspan Hfree Hs Ht HR". iEval (rewrite Hx) in "Hs". iEval (rewrite Hy) in "Ht".
      by iApply ("Hnext" with "Hspan (Hclose Hfree) (Hback Hs Ht HR)").
  Qed.
End Loan.
