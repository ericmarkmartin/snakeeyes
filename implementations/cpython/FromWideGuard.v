From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell Probe BufferMethods SequenceCheck DiagnosticCall
  UCS4Widen FromWideWord FromWideScanFrame FromWideFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_rejected (p : loc) n := (bool_decide (p = NULL_loc) && bool_decide (n ≠ 0))%bool.

Definition fw_invalid f :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (ff_in f)))%E (Val NULL_loc))
    (BinOp (NeOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val (ff_size f)))%E
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32))).

Section Guard.
  Context `{!refinedcG Σ}.

  Lemma fw_guard p n input :
    source p n input -∗
    ⌜fw_rejected p n = (negb (present input) && negb (n =? 0))%bool⌝ ∗ □ wp_if_precond p.
  Proof.
    iIntros "Hsrc". rewrite /fw_rejected. destruct input as [s|].
    - iDestruct "Hsrc" as "[(%Hnz & _) Hsrc]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hb".
      iSplit; last by iModIntro; iApply wp_if_precond_alloc.
      rewrite bool_decide_false; first done. by intros ->.
    - iDestruct "Hsrc" as %->. iSplit; last by iModIntro; iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iPureIntro. destruct (Z.eqb_spec n 0); case_bool_decide; done.
  Qed.

  Lemma read_fw_rejected f p n :
    wp_if_precond p -∗ reads_flag (fw_args f p n) (fw_invalid f) (fw_rejected p n).
  Proof.
    iIntros "Htest".
    iAssert (□ wp_if_precond p)%I with "[Htest]" as "#Hpre".
    { rewrite /wp_if_precond. destruct p.1; iDestruct "Htest" as "#Htest"; done. }
    iApply flag_and.
    - iIntros "!>" (Φ) "[Ha Hb] Hnext". iApply wp_left_operand.
      iApply (read_cursor with "Ha"). iIntros "Ha". iApply (wp_pointer_null with "Hpre").
      iApply ("Hnext" with "[] [$Ha $Hb]"). by rewrite i2v_bool_Some.
    - iIntros "!> _ !>" (Φ) "[Ha Hb] Hnext". iApply wp_left_operand.
      iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb". iApply wp_right_operand.
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_ne _ _ _ n 0); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Ha $Hb]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wps_fw_guard e r f p n Φ :
    wp_if_precond p -∗ fw_args f p n -∗ fw_space f -∗
    (if fw_rejected p n then WP internal_error (fw_bad e) (fw_file e) (i2v 2012 i32)
       {{ _, Φ (val_of_loc NULL_loc) }}
     else fw_args f p n -∗ fw_space f -∗ WPs Goto "#1" {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto "#0" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros "Htest Hargs (Hd & Hm & Hn & Hwork) Hnext".
    iPoseProof (read_fw_rejected f p n with "Htest") as "#Hread".
    fw_jump r. wps_bind. iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iApply (wps_set_integer _ u32 (i2v 0 u32) 0 _ _ _ ltac:(done) with "Hm"). iIntros "Hm".
    iDestruct (forget_integer with "Hm") as "Hm".
    wps_bind. iApply ("Hread" with "Hargs"). iIntros (v Hv) "Hargs".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct (fw_rejected p n).
    - fw_jump r. rewrite /AddrOf. wps_bind. iApply (wp_wand with "Hnext"). iIntros (u) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      by iApply (fw_forget with "Hargs [$Hd $Hm $Hn $Hwork] HΦ").
    - fw_jump r. by iApply ("Hnext" with "Hargs [$Hd $Hm $Hn $Hwork]").
  Qed.
End Guard.
