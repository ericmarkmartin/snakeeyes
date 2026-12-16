From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import CFunctionClass DiagnosticCall UnicodeJoinFrame UnicodeAppendFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Inductive ua_site := MissingSlot | BadOperands.
Definition ua_line site := match site with MissingSlot => 11249 | BadOperands => 11256 end.
Definition ua_probe site := match site with MissingSlot => "#31" | BadOperands => "#26" end.
Definition ua_finish site := match site with MissingSlot => "#32" | BadOperands => "#27" end.
Definition ua_install site := match site with MissingSlot => "#33" | BadOperands => "#28" end.
Definition ua_keep site := match site with MissingSlot => "#34" | BadOperands => "#29" end.

Definition ua_pending e :=
  BinOp (EqOp i32) PtrOp PtrOp (UnOp (CastOp PtrOp) (IntOp i32) (i2v 0 i32))
    (Call (Val (ua_occurred e)) []).

Definition ua_raise e site :=
  internal_error (ua_bad e) (ua_file e) (i2v (ua_line site) i32).

Section Report.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Definition ua_report e site R :=
    (WP Call (Val (ua_occurred e)) [] {{ v,
      ∃ p : loc, ⌜v = val_of_loc p⌝ ∗ wp_if_precond p ∗
        if bool_decide (p = NULL_loc) then WP ua_raise e site {{ _, R }} else R }})%I.

  (* These are distinct CPython diagnostic sites. A preexisting error
     skips the internal-error call at either site. *)
  Lemma wps_ua_report e s site R Φ :
    ua_report e site R -∗
    (R -∗ WPs Goto (ua_finish site) {{ ua_blocks e s, ua_post s Φ }}) -∗
    WPs Goto (ua_probe site) {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "Hreport Hnext".
    iApply (wps_goto _ _ _
      (if{IntOp i32, Some (ua_finish site)}: ua_pending e
       then Goto (ua_install site) else Goto (ua_keep site))%E); first by destruct site.
    iNext. wps_bind. rewrite /ua_pending. iApply wp_left_operand.
    iApply wp_cast_int_null; first done. iNext. iApply wp_right_operand.
    iApply (wp_wand with "Hreport"). iIntros (v) "(%p & -> & Hpre & Hresult)".
    iApply (wp_null_left with "Hpre"). case_bool_decide.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ (expr: ua_raise e site; Goto (ua_finish site))%E);
        first by destruct site.
      iNext. wps_bind. iApply (wp_wand with "Hresult"). iIntros (v) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. by iApply "Hnext".
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto (ua_finish site))); first by destruct site.
      iNext. by iApply "Hnext".
  Qed.
End Report.
