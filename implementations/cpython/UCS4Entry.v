From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Forward.
From SnakeEyes.CPython Require Import UCS4Code ArgumentFrame DiagnosticCall Probe BufferMethods.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition transfer (api h p : loc) (cv fv : val) :=
  Call (Val api) [Val h; Val p; Val cv; Val fv].

Definition transfer_bad (p : loc) (cap : Z) :=
  (bool_decide (p = NULL_loc) || bool_decide (cap < 0))%bool.

Definition transfer_test (a b : loc) :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (Val NULL_loc))
    (BinOp (LtOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val b))%E
       (UnOp (CastOp (IntOp i64)) (IntOp i32) (Val (i2v 0 i32)))).

Ltac ucs_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Entry.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma read_transfer_bad a b p cv cap :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    val_to_Z cv i64 = Some cap -> wp_if_precond p -∗
    reads_flag (a ↦ val_of_loc p ∗ b ↦ cv) (transfer_test a b) (transfer_bad p cap).
  Proof.
    iIntros (Ha Hb Hcap) "Htest".
    iAssert (□ wp_if_precond p)%I with "[Htest]" as "#Hpre".
    { rewrite /wp_if_precond. destruct p.1; iDestruct "Htest" as "#Htest"; done. }
    iApply flag_or.
    - iIntros "!>" (Φ) "[Ha Hb] Hnext". iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_pointer_null with "Hpre"). iApply ("Hnext" with "[] [$Ha $Hb]").
      by rewrite i2v_bool_Some.
    - iIntros "!>" (Φ) "[Ha Hb] Hnext". iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hb Hcap with "Hb"). iIntros "Hb".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|].
      iNext. iApply (wp_int_lt _ _ _ cap 0); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Ha $Hb]"). by rewrite i2v_bool_Some.
  Qed.

  Definition transfer_call file bad core h p cv fv cap Φ :=
    (if transfer_bad p cap then
       WP internal_error bad file (i2v 2536 i32) {{ _, Φ (val_of_loc NULL_loc) }}
     else WP transfer core h p cv fv {{ Φ }})%I.

  Theorem wp_PyUnicode_AsUCS4 api file bad core h p cv fv cap flag Φ :
    val_to_Z cv i64 = Some cap -> val_to_Z fv i32 = Some flag ->
    fntbl_entry api (impl_PyUnicode_AsUCS4 file bad core) -∗ wp_if_precond p -∗
    transfer_call file bad core h p cv fv cap Φ -∗ WP transfer api h p cv fv {{ Φ }}.
  Proof.
    iIntros (Hcap Hflag) "Hfn Htest Hnext".
    iApply (wp_argument_frame [("string", PtrOp); ("target", PtrOp);
      ("targetsize", IntOp i64); ("copy_null", IntOp i32)] _ api
      [val_of_loc h; val_of_loc p; cv; fv] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hb & Hc & Hf & _)".
    iPoseProof (read_transfer_bad _ _ _ _ _ Harg0 Harg1 Hcap with "Htest") as "#Hread".
    ucs_jump. wps_bind. iApply ("Hread" with "[$Hb $Hc]"). iIntros (r Hr) "[Hb Hc]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hr). iEval (rewrite /transfer_call) in "Hnext".
    destruct (transfer_bad p cap).
    - ucs_jump. rewrite /AddrOf. wps_bind. iApply (wp_wand with "Hnext").
      iIntros (v) "Hv". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. by iFrame.
    - ucs_jump. ucs_jump. wps_bind.
      iApply (wp_load_call core [("string", PtrOp); ("target", PtrOp);
        ("targetsize", IntOp i64); ("copy_null", IntOp i32)] [arg; arg0; arg1; arg2]
        [val_of_loc h; val_of_loc p; cv; fv] with "[$Ha $Hb $Hc $Hf]");
        [by repeat constructor|check_arguments|done|].
      iIntros "Hargs". iApply (wp_wand with "Hnext"). iIntros (v) "Hv".
      iApply wps_return. by iFrame.
  Qed.

  (* The allocating export enters the same worker with NULL, capacity
     zero and the termination flag set. It bypasses the bad-target test. *)
  Theorem wp_PyUnicode_AsUCS4Copy api core h Φ :
    fntbl_entry api (impl_PyUnicode_AsUCS4Copy core) -∗
    WP transfer core h NULL_loc (i2v 0 i64) (i2v 1 i32) {{ Φ }} -∗
    WP call_ptr api h {{ Φ }}.
  Proof.
    iIntros "Hfn Hnext". iApply (wp_pointer_blocks "string" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". ucs_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value. simpl.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply @wp_value. simpl. iApply (wp_wand with "Hnext"). iIntros (v) "Hv".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Entry.
