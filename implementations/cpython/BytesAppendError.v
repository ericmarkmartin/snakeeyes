From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen ByteArrayConcatError
  BytesConcatFrame BytesConcatClear BytesAppendFrame.

Local Open Scope string_scope.

Section Diagnostic.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma ip_diagnostic_frame b p q (A P Q : iProp Σ) :
    ac_diagnostic_with b p q P Q -∗ ac_diagnostic_with b p q (A ∗ P) (A ∗ Q).
  Proof.
    iIntros "[$ Hdiagnostic]".
    iDestruct "Hdiagnostic" as (exc t u left right) "[Hfields Hcall]".
    iExists exc, t, u, left, right. iFrame "Hfields". iIntros "[HA HP] Hfields".
    iApply (wp_wand with "(Hcall HP Hfields)"). iIntros (v) "HQ". by iFrame.
  Qed.

  (* The left type is read from *pv only after GetBuffer fails.
     The formatter receives this slot back and may reenter before
     CPython reloads it for the final clear. *)
  Definition ip_rejected e view pv q Φ :=
    (∃ p, pointer_word pv p ∗ ac_diagnostic_with (bc_buffers e) p q
      (pointer_word pv p) (ip_clear e view pv Φ))%I.

  Lemma wps_ip_rejected e s pv q Φ :
    pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗
    ip_temps s -∗ bc_oldsize s ↦|it_layout i64| -∗ ip_rejected e (bc_view s) pv q Φ -∗
    WPs Goto "#16" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Ha Hb Htemps Hold (%p & Hp & Hdiag)".
    iPoseProof (read_cursor (bc_left s) pv) as "#Hpv".
    iPoseProof (read_word _ _ _ p with "Hpv") as "#Harg".
    iPoseProof (ip_diagnostic_frame _ _ _ (pointer_word (bc_left s) pv) with "Hdiag") as "Hdiag".
    iPoseProof (wp_ac_report_from with "Harg [$Ha $Hp] Hb Hdiag") as "Hreport".
    bc_jump. wps_bind. iApply (wp_wand with "Hreport").
    iIntros (r) "(Hb & Ha & Hclear)". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (forget_word with "Hb") as "Hb".
    by iApply (wps_ip_clear e s BCGetFailure pv Φ with "[$Ha $Hb $Htemps $Hold] Hclear").
  Qed.
End Diagnostic.
