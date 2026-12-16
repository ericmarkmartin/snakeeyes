From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ReserveCells BytesConcatFrame ClearSlot UnicodeJoinFrame
  UnicodeAppendFrame.

Local Open Scope string_scope.

Section Cleanup.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ua_error e pv p Φ := clear_slot (ua_dec e) pv p (Φ VOID).

  Lemma wps_ua_error e s pv p Φ :
    ua_side s pv -∗ uj_locals (ua_shared s) -∗ pointer_word pv p -∗ ua_error e pv p Φ -∗
    WPs Goto "error" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "[Ha Ht] Hlocals Hp Herror". uj_jump.
    iApply (wps_goto _ _ _ (clear_load (ua_clear s) (ua_slot s) "#10" "#11")); first done.
    iNext. iApply (wps_clear_slot _ _ _ _ _ _ _ "#7" with "Ha Hp Ht Herror");
      [done|done|].
    iIntros "Ha Ht Hpost". uj_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    uj_jump. iApply wps_return. by iFrame.
  Qed.

  Lemma wps_ua_return e s pv Φ :
    ua_side s pv -∗ uj_locals (ua_shared s) -∗ Φ VOID -∗
    WPs Goto "#6" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "[Ha Ht] Hlocals Hpost". iDestruct (forget_word with "Ha") as "Ha".
    uj_jump. iApply wps_return. by iFrame.
  Qed.
End Cleanup.
