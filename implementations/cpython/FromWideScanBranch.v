From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell DiagnosticCall
  FromWideWord FromWideScanFrame FromWideScanStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition mf_continue r :=
  match r with WideCast => "__cerb_continue0" | WideWord => "__cerb_continue8" end.

Definition fw_diagnostic e (cls : loc) (ch : val) :=
  Call (Val (fw_report e)) [Val cls; Val (fw_format e); Val ch; Val (i2v 1114111 i32)].

Section Branch.
  Context `{!refinedcG Σ}.

  Lemma wps_mf_continue e r f (updated : bool) Φ :
    WPs Goto "#1" {{ mf_blocks e r f, mf_post f Φ }} -∗
    WPs Goto (if updated then "#7" else "#8") {{ mf_blocks e r f, mf_post f Φ }}.
  Proof.
    iIntros "Hnext". iApply (wps_goto _ _ _ (Goto "#4")); first by destruct r, updated. iNext.
    iApply (wps_goto _ _ _ (Goto (mf_continue r))); first by destruct r. iNext.
    iApply (wps_goto _ _ _ (Goto "#1")); first by destruct r. by iNext.
  Qed.

  (* A value above U+10FFFF always exceeds the running maximum.
     Hence the conditional range check detects the first invalid unit. *)
  Lemma wps_mf_peak e r f c m k Φ :
    c ∈ i32 -> codepoint k ->
    integer_field (mf_ch f) u32 (as_word c) -∗
    pointer_word (mf_peak f) m -∗ integer_field m u32 k -∗
    (integer_field (mf_ch f) u32 (as_word c) -∗
      pointer_word (mf_peak f) m -∗ integer_field m u32 (Z.max k (as_word c)) -∗
      WPs Goto (if is_codepoint c then "#1" else "#6") {{ mf_blocks e r f, mf_post f Φ }}) -∗
    WPs Goto (if decide (k < as_word c) then "#5" else "#8")
      {{ mf_blocks e r f, mf_post f Φ }}.
  Proof.
    iIntros (Hc Hk) "Hch Hm Hval Hnext".
    have Hvalid := as_word_valid _ Hc. rewrite -as_word_codepoint in Hvalid.
    case_decide as Hgt.
    - iApply (wps_mf_update with "Hch Hm Hval"). iIntros "Hch Hm Hval".
      rewrite Z.max_r; last lia. iSpecialize ("Hnext" with "Hch Hm Hval").
      case_decide as Hok.
      + rewrite (proj1 Hvalid Hok). by iApply (wps_mf_continue _ _ _ true).
      + destruct (is_codepoint c) eqn:Hok'; last done. exfalso. by apply Hok, Hvalid.
    - have Hwithin : as_word c ≤ 1114111 by unfold codepoint in Hk; lia.
      rewrite (proj1 Hvalid Hwithin) Z.max_l; last lia.
      iApply (wps_mf_continue _ _ _ false). by iApply ("Hnext" with "Hch Hm Hval").
  Qed.

  Definition fw_range e c (P : iProp Σ) :=
    (∃ cls, error_symbol (fw_value e) cls ∗
      (error_symbol (fw_value e) cls -∗ ∀ v, ⌜val_to_Z v u32 = Some (as_word c)⌝ -∗
        WP fw_diagnostic e cls v {{ _, P }}))%I.

  Definition mf_raise e f :=
    (expr: Call (Val (fw_report e)) [use{PtrOp} (Val (fw_value e)); Val (fw_format e);
      use{IntOp u32} (Val (mf_ch f)); Val (i2v 1114111 i32)];
      Return (UnOp NegOp (IntOp i32) (i2v 1 i32)))%E.

  Lemma wps_mf_raise e r f c Φ :
    integer_field (mf_ch f) u32 (as_word c) -∗
    fw_range e c (mf_ch f ↦|it_layout u32| -∗ mf_post f Φ (i2v (-1) i32)) -∗
    WPs Goto "#6" {{ mf_blocks e r f, mf_post f Φ }}.
  Proof.
    iIntros "Hch (%cls & Hsym & Hreport)".
    iApply (wps_goto _ _ _ (mf_raise e f)); first by destruct r. iNext.
    rewrite /mf_raise. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_error_symbol with "Hsym"). iIntros "Hsym".
    iApply @wp_value. iApply (wp_read_integer with "Hch"). iIntros (v Hv) "Hch".
    iApply @wp_value. iApply (wp_wand with "(Hreport Hsym [//])").
    iIntros (u) "Hnext". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. iApply "Hnext". by iApply forget_integer.
  Qed.
End Branch.
