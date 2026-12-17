From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeMaximum
  UnicodeScanClass UnicodeScanFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition us_save f c (next : stmt) :=
  (Val (sf_char f) <-{IntOp u32} UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v (class_limit c) i32);
   Val (sf_mask f) <-{IntOp u32} i2v (us_mask c) u32; next)%E.

Definition us_at_limit (group : bool) := if group then "#22" else "#13".
Definition us_more (group : bool) := if group then "#23" else "#14".
Definition us_choose (group : bool) := if group then "#18" else "#9".
Definition us_resume (group : bool) := if group then "#19" else "#10".
Definition us_latin (group : bool) := if group then "#20" else "#11".
Definition us_bmp (group : bool) := if group then "#21" else "#12".

Definition us_update group c :=
  if bool_decide (us_mask c = us_mask CompactASCII) then us_latin group else us_bmp group.

Lemma us_update_lookup w f group c :
  c = CompactASCII ∨ c = CompactLatin ->
  us_blocks w f !! us_update group c =
    Some (us_save f (us_next c) (Goto (us_resume group))).
Proof. intros [-> | ->]; by destruct w, group. Qed.

Section Save.
  Context `{!refinedcG Σ}.

  Lemma wps_us_save f c next Q Φ :
    sf_char f ↦|it_layout u32| -∗ sf_mask f ↦|it_layout u32| -∗
    (integer_field (sf_char f) u32 (class_limit c) -∗ integer_field (sf_mask f) u32 (us_mask c) -∗
     WPs next {{ Q, Φ }}) -∗ WPs us_save f c next {{ Q, Φ }}.
  Proof.
    iIntros "Hch Hm Hnext". rewrite /us_save.
    iApply (wps_set_cast _ _ _ (class_limit c) with "Hch"); [by destruct c|by destruct c|]. iIntros "Hch".
    iApply (wps_set_integer _ _ _ (us_mask c) with "Hm"); first by destruct c.
    by iApply ("Hnext" with "Hch").
  Qed.

  Lemma wps_us_again w f group Φ :
    WPs Goto (us_test group) {{ us_blocks w f, Φ }} -∗
    WPs Goto (us_again w group) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros "H". iApply (wps_goto _ _ _ (Goto (us_test group))); first by destruct w, group.
    by iNext.
  Qed.

  Lemma wps_us_update w f group c Φ :
    c = CompactASCII ∨ c = CompactLatin ->
    us_state w f c -∗
    (us_state w f (us_next c) -∗ WPs Goto (us_test group) {{ us_blocks w f, Φ }}) -∗
    WPs Goto (us_update group c) {{ us_blocks w f, Φ }}.
  Proof.
    iIntros (Hc) "(Hl & Hch & Hm & Hb & Hu) Hnext".
    iApply (wps_goto _ _ _ _ (us_update_lookup w f group c Hc)). iNext.
    iDestruct (forget_integer with "Hch") as "Hch".
    iDestruct (forget_integer with "Hm") as "Hm".
    iApply (wps_us_save with "Hch Hm"). iIntros "Hch Hm".
    iApply (wps_goto _ _ _ (Goto (us_again w group))); first by destruct w, group. iNext.
    iApply wps_us_again. by iApply ("Hnext" with "[$Hl $Hch $Hm $Hb $Hu]").
  Qed.
End Save.
