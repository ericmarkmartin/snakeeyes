From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import TruthOps UnicodeJoinFrame UnicodeConcatTest.

Local Open Scope Z_scope.

Definition ut_check_arg e (a : loc) :=
  ((Call (Val (uc_ensure e)) [(use{PtrOp} (Val a))%E]) <{IntOp i32, IntOp i32, i32} (i2v 0 i32))%E.

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (yes no : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wp_ut_guard e a p yes no fail pass Φ :
    has_layout_loc a void* ->
    fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    uc_try e (uc_left_format e) p yes no -∗ a ↦ val_of_loc p -∗
    ((a ↦ val_of_loc p -∗ yes -∗ WP pass {{ Φ }}) ∧
     (a ↦ val_of_loc p -∗ no -∗ WP fail {{ Φ }})) -∗
    WP IfE (IntOp i32) (ut_check_arg e a) fail pass {{ Φ }}.
  Proof.
    iIntros (Ha) "Hfn Htry Ha Hnext". wp_bind. rewrite /ut_check_arg.
    iApply wp_left_operand. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_uc_try with "Hfn Htry") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[-> Hyes]|[-> Hno]]".
    - iApply (wp_order _ _ _ 0 0 false); [done|done|]. iNext.
      iApply (wp_if_int _ _ _ _ _ 0); first done. iDestruct "Hnext" as "[Hnext _]".
      by iApply ("Hnext" with "Ha Hyes").
    - iApply (wp_order _ _ _ (-1) 0 false); [done|done|]. iNext.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iDestruct "Hnext" as "[_ Hnext]".
      by iApply ("Hnext" with "Ha Hno").
  Qed.

  (* The second type check only happens if the first succeeds.
     Whichever operand fails transfers its own resources to the
     corresponding diagnostic, including the actual type name. *)
  Definition ut_check_pair e p q yes no :=
    uc_try e (uc_left_format e) p (uc_try e (uc_left_format e) q yes no) no.

  Lemma wp_ut_checks e a b p q yes no :
    has_layout_loc a void* -> has_layout_loc b void* ->
    fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    ut_check_pair e p q yes no -∗ a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗
    WP (ut_check_arg e a ||{IntOp i32, IntOp i32, i32} ut_check_arg e b)%E {{ v,
      a ↦ val_of_loc p ∗ b ↦ val_of_loc q ∗
        ((⌜v = i2v 0 i32⌝ ∗ yes) ∨ (⌜v = i2v 1 i32⌝ ∗ no)) }}.
  Proof.
    iIntros (Ha Hb) "#Hfn Htry Ha Hb". rewrite /LogicalOr.
    iApply (wp_ut_guard _ _ _ _ _ _ _ _ Ha with "Hfn Htry Ha"). iSplit.
    - iIntros "Ha Htry". iApply (wp_ut_guard _ _ _ _ _ _ _ _ Hb with "Hfn Htry Hb"). iSplit.
      + iIntros "Hb Hyes". iApply @wp_value. iFrame "Ha Hb". by iLeft; iFrame.
      + iIntros "Hb Hno". iApply @wp_value. iFrame "Ha Hb". by iRight; iFrame.
    - iIntros "Ha Hno". iApply @wp_value. iFrame "Ha Hb". by iRight; iFrame.
  Qed.
End Check.
