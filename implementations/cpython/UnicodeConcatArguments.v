From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells TruthOps Probe UCS4Widen UnicodeJoinFrame
  UnicodeConcatFrame UnicodeJoinGuard UnicodeEnsure UnicodeConcatTest.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Arguments.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uc_args e p q (yes no : iProp Σ) :=
    uc_try e (uc_left_format e) p
      (uc_try e (uc_right_format e) q yes no) no.

  Lemma wps_uc_second e s p q Φ :
    uj_args s p q -∗ uj_temps s -∗
    uc_try e (uc_right_format e) q
      (uj_args s p q -∗ uj_temps s -∗ WPs Goto "#2" {{ uc_blocks e s, uc_post s Φ }})
      (Φ (val_of_loc NULL_loc)) -∗
    WPs Goto "#1" {{ uc_blocks e s, uc_post s Φ }}.
  Proof.
    iIntros "[Ha Hb] Hs (%P & %ok & #Hcheck & HP & Hnext)".
    uj_jump. wps_bind.
    iApply ("Hcheck" $! (uj_right s) with "[$Hb $HP]").
    iIntros (v Hv) "[Hb HP]". iSpecialize ("Hnext" with "HP").
    iApply wps_if; first exact Hv. destruct ok.
    - uj_jump. by iApply ("Hnext" with "[$Ha $Hb] Hs").
    - uj_jump. wps_bind. iPoseProof (wp_uc_report with "Hb Hnext") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[Hb Hout]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. iFrame "Hout". by iApply (uj_close with "[$Ha $Hb] Hs").
  Qed.

  (* Only the first check calls ensure_unicode. On a left error the
     body returns immediately without touching any right-hand fields. *)
  Lemma wp_uc_arguments api e p q Φ :
    fntbl_entry api (uc_body e) -∗ fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    uc_args e p q
      (∀ s, uj_args s p q -∗ uj_temps s -∗ WPs Goto "#2" {{ uc_blocks e s, uc_post s Φ }})
      (Φ (val_of_loc NULL_loc)) -∗ WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hensure Hargs". iApply (wp_uc_frame with "Hfn").
    iIntros (s) "[Ha Hb] Hs". uj_jump. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iPoseProof (wp_uc_try with "Hensure Hargs") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[[-> Hnext]|[-> Hout]]".
    - iApply (wp_order _ _ _ 0 0 false); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. uj_jump.
      iApply (wps_uc_second with "[$Ha $Hb] Hs").
      iDestruct "Hnext" as (P ok) "(Hcheck & HP & Hnext)".
      iExists P, ok. iFrame "Hcheck HP". iIntros "HP".
      iSpecialize ("Hnext" with "HP"). destruct ok; last done.
      by iApply ("Hnext" $! s).
    - iApply (wp_order _ _ _ (-1) 0 false); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. uj_jump.
      iApply wps_return. iFrame "Hout". by iApply (uj_close with "[$Ha $Hb] Hs").
  Qed.
End Arguments.
