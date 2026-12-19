From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Forward Stack Branch.
From SnakeEyes.CPython Require Import ArgumentFrame ReserveCells UnicodeJoinFrame UnicodeJoinEmpty
  UnicodeCompareCheck UnicodeCompareError.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Public.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* A failed flag test reports TypeError and bypasses identity and
     the worker. After both pass, even the data pointers can remain
     completely hidden when the two object addresses coincide. *)
  Theorem wp_PyUnicode_Compare api f p q Φ :
    fntbl_entry api (uo_export f) -∗
    uo_checked (uo_types f) p q
      (uj_matches p q (Φ (i2v 0 i32)) (WP call_pair (uo_worker f) p q {{ Φ }}))
      (uo_rejected f p q (Φ (i2v (-1) i32))) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Htest".
    iApply (wp_argument_frame [("left", PtrOp); ("right", PtrOp)] _ api
      [val_of_loc p; val_of_loc q] with "Hapi"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hb & _)".
    uj_jump. wps_bind.
    iPoseProof (wp_uo_guard _ arg arg0 with "[$Ha] [$Hb] Htest") as "Hrun"; [done|done|].
    iApply (wp_wand with "Hrun"). iIntros (v) "(Ha & Hb & [[%Hv Hsame]|[%Hv Herr]])".
    - iApply wps_if; first exact Hv. uj_jump.
      iApply (wps_uj_compare with "Ha Hb Hsame"). iSplit.
      + iIntros "[_ Ha] [_ Hb] Hz". uj_jump. iApply wps_return. by iFrame.
      + iIntros "[_ Ha] [_ Hb] Hworker". uj_jump. uj_jump.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
        iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
        iApply (wp_wand with "Hworker"). iIntros (r) "Hpost". iApply wps_return. by iFrame.
    - iApply wps_if; first exact Hv. uj_jump. uj_jump.
      wps_bind. iPoseProof (wp_uo_message with "Ha Hb Herr") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "([_ Ha] & [_ Hb] & Hpost)".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. by iFrame.
  Qed.
End Public.
