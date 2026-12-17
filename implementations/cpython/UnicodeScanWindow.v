From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Input UCS4Branch
  UnicodeCopyLoops.

Local Open Scope Z_scope.

Section Window.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* Keep the enclosing span live across both loops. The cursor
     comparison is evaluated even on an empty remaining window. *)
  Definition us_window d width s R :=
    (□ (R -∗ ∃ q (P : iProp Σ), ⌜P ⊢ alloc_alive_loc (source_at d width (length s))⌝ ∗
      d ↦{q} native_units width s ∗ P ∗
      (d ↦{q} native_units width s -∗ P -∗ R)))%I.

  Lemma us_window_span d q width s :
    0 < character_count s -> ⊢ us_window d width s (d ↦{q} native_units width s).
  Proof.
    intros Hn. iIntros "!> [H A]".
    iExists (q/2)%Qp, (d ↦{q/2} native_units width s)%I.
    iSplit; first by iPureIntro; apply cw_live.
    iFrame. iIntros "H A". by iSplitL "H".
  Qed.

  Lemma us_prefix d width xs ys R :
    us_window d width (xs ++ ys) R -∗ us_window d width xs R.
  Proof.
    iIntros "#Hwindow !> HR".
    iDestruct ("Hwindow" with "HR") as (q P Hlive) "(Hsrc & HP & Hclose)".
    iEval (rewrite native_split) in "Hsrc". iDestruct "Hsrc" as "[Hx Hy]".
    iExists q, (source_at d width (length xs) ↦{q} native_units width ys ∗ P)%I.
    iSplit.
    { iPureIntro. iIntros "[_ HP]".
      iApply (alloc_alive_loc_mono (source_at d width (length (xs ++ ys)))); first done.
      by iApply Hlive. }
    iFrame. iIntros "Hx [Hy HP]". iApply ("Hclose" with "[Hx Hy] HP").
    rewrite native_split. by iFrame.
  Qed.

  Lemma us_suffix d width xs ys R :
    us_window d width (xs ++ ys) R -∗ us_window (source_at d width (length xs)) width ys R.
  Proof.
    iIntros "#Hwindow !> HR".
    iDestruct ("Hwindow" with "HR") as (q P Hlive) "(Hsrc & HP & Hclose)".
    iEval (rewrite native_split) in "Hsrc". iDestruct "Hsrc" as "[Hx Hy]".
    iExists q, (d ↦{q} native_units width xs ∗ P)%I.
    iSplit.
    { rewrite source_at_add -length_app. iPureIntro. iIntros "[_ HP]". by iApply Hlive. }
    iFrame. iIntros "Hy [Hx HP]". iApply ("Hclose" with "[Hx Hy] HP").
    rewrite native_split. by iFrame.
  Qed.

  Lemma wp_us_compare a b d width s R (Φ : val -> iProp Σ) :
    us_window d width s R -∗
    pointer_word a d -∗ pointer_word b (source_at d width (length s)) -∗ R -∗
    (pointer_word a d -∗ pointer_word b (source_at d width (length s)) -∗ R -∗
      Φ (i2v (bool_to_Z (bool_decide (0 < character_count s))) i32)) -∗
    WP BinOp (LtOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (use{PtrOp} (Val b))%E {{ Φ }}.
  Proof.
    iIntros "#Hwindow Ha Hb HR Hnext".
    iDestruct ("Hwindow" with "HR") as (q P Hlive) "(Hsrc & HP & Hclose)".
    iApply (wp_native_compare _ _ _ _ _ _ _ _ Hlive with "Ha Hb Hsrc HP").
    iIntros "Ha Hb Hsrc HP". by iApply ("Hnext" with "Ha Hb (Hclose Hsrc HP)").
  Qed.
End Window.
