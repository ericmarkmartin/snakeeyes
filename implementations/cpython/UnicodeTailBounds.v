From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeAdjust UnicodeClip UnicodeTailFrame UnicodeTailRoute.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Bounds.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_ut_adjust e f p q s i j dir P Φ :
    reads_size P (call_ptr (ut_length e) p) (character_count s) -∗
    ut_args f p q i j dir -∗ P -∗
    (ut_args f p q (ut_start s i) (ut_stop s j) dir -∗ P -∗
      WPs Goto "#2" {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#0" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros "#Hlen (Hp & Hq & Hi & Hj & Hd) HP Hnext".
    have Hsize : 0 ≤ character_count s by rewrite /character_count; lia.
    ut_jump. iApply (wps_ua_clip _ _ _ _ _ _ _ _ _ _ "#29" "#32" "#30" "#31" "#1" _ _ Hsize
      with "Hlen Hp HP Hj"); try by rewrite /ut_blocks lookup_fmap.
    iIntros "Hp HP Hj". ut_jump.
    iApply (wps_ua_adjust _ _ _ _ _ _ _ _ _ _ "#24" "#25" "#2" _ _ Hsize
      with "Hlen Hp HP Hi"); try by rewrite /ut_blocks lookup_fmap.
    iIntros "Hp HP Hi". by iApply ("Hnext" with "[$Hp $Hq $Hi $Hj $Hd] HP").
  Qed.
End Bounds.
