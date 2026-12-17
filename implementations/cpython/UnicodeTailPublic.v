From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Text Stack Branch Forward.
From SnakeEyes.CPython Require Import ArgumentFrame TruthOps UnicodeJoinFrame
  UnicodeTailCode UnicodeTailCheck.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Ltac ut_api_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Export.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ut_worker worker p q iv jv dv Φ :=
    (WP search_expr worker (p,q,iv,jv,dv) {{ v, ∃ n,
      ⌜val_to_Z v i32 = Some n⌝ ∗ (∀ r, ⌜val_to_Z r i64 = Some n⌝ -∗ Φ r) }})%I.

  (* The public wrapper widens the worker's int and reserves -1
     for a failed type check, which skips the worker altogether. *)
  Theorem wp_PyUnicode_Tailmatch api worker checks p q iv jv dv i j dir Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z dv i32 = Some dir ->
    fntbl_entry api (impl_PyUnicode_Tailmatch (uc_ensure checks) worker) -∗
    fntbl_entry (uc_ensure checks) (uc_ensure_body checks) -∗
    ut_check_pair checks p q (ut_worker worker p q iv jv dv Φ) (Φ (i2v (-1) i64)) -∗
    WP search_expr api (p,q,iv,jv,dv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj Hd) "Hapi Hcheck Htry".
    iApply (wp_argument_frame [("str", PtrOp); ("substr", PtrOp); ("start", IntOp i64);
      ("end", IntOp i64); ("direction", IntOp i32)] _ api
      [val_of_loc p; val_of_loc q; iv; jv; dv] with "Hapi"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hb & Hi & Hj & Hd & _)".
    ut_api_jump. wps_bind.
    iPoseProof (wp_ut_checks _ _ _ _ _ _ _ Harg Harg0 with "Hcheck Htry Ha Hb") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(Ha & Hb & [[-> Hworker]|[-> Hbad]])".
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. ut_api_jump. ut_api_jump.
      wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
      iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
      iApply (wp_int_local with "Hi"); [done|exact Hi|]. iIntros "Hi".
      iApply (wp_int_local with "Hj"); [done|exact Hj|]. iIntros "Hj".
      iApply (wp_int_local with "Hd"); [done|exact Hd|]. iIntros "Hd".
      iApply (wp_wand with "Hworker"). iIntros (v) "(%n & %Hv & Hpost)".
      iApply (wp_integer_cast _ _ _ _ _ Hv).
      { have Hbound := val_to_Z_in_range _ _ _ Hv. change (-2^31 ≤ n ≤ 2^31-1) in Hbound.
        change (-2^63 ≤ n ≤ 2^63-1). lia. }
      iIntros (u Hu). iApply wps_return. iFrame. by iApply "Hpost".
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. ut_api_jump.
      wps_bind. iApply wp_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
      iApply wps_return. by iFrame.
  Qed.
End Export.
