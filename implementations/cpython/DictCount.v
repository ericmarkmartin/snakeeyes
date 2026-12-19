From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Unary Stack.
From SnakeEyes.CPython Require Import Fields TruthOps Probe SequenceCheck Payload
  FeatureSizes DictCountCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Count.
  Context `{!refinedcG Σ}.

  (* The inline and the public checked entry use the same ma_used loan.
     The inline body assumes a valid dictionary and has no class test. *)
  Lemma read_PyDict_GET_SIZE api p n :
    fntbl_entry api impl_PyDict_GET_SIZE -∗
    reads_size (dict_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hdict HΦ".
    iApply (wp_one_local "op" "mp" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply wps_goto; [done|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iPoseProof (read_local tmp p Htmp) as "#Hread".
    iApply (read_int_field _ _ _ struct_dictionary "ma_used" i64 n _
      ltac:(by eexists) with "Hread Htmp Hdict").
    iIntros (v Hv) "Htmp Hdict". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp").
    by iApply ("HΦ" with "[] Hdict").
  Qed.

  Definition no_keywords_expr api a :=
    LogicalOr (IntOp i32) (IntOp i32) i32 (is_null_arg a)
      (BinOp (EqOp i32) (IntOp i64) (IntOp i64) (size_call_expr api a)
        (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32))).

  (* Here kwargs is known to be a dictionary, so the second expression
     of the short-circuit test is evaluated exactly once. *)
  Lemma read_no_keywords api a p n :
    has_layout_loc a void* ->
    fntbl_entry api impl_PyDict_GET_SIZE -∗
    reads_flag (a ↦ val_of_loc p ∗ dict_size p n) (no_keywords_expr api a) (bool_decide (n = 0)).
  Proof.
    iIntros (Ha) "#Hfn".
    iApply (flag_or _ _ _ false (bool_decide (n = 0)) with "[] []").
    - iIntros "!>" (Φ) "[Ha Hdict] HΦ".
      iAssert (loc_in_bounds p 0) as "#Hbounds".
      { iDestruct "Hdict" as "[Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_test_nonnull with "Hbounds"). by iApply ("HΦ" with "[] [$Ha $Hdict]").
    - iIntros "!>" (Φ) "Hparams HΦ".
      iPoseProof (read_PyDict_GET_SIZE _ p n with "Hfn") as "#Hget".
      iPoseProof (read_size_call a p _ _ _ Ha with "Hget") as "#Hsize".
      iApply wp_left_operand. iApply ("Hsize" with "Hparams"). iIntros (v Hv) "Hparams".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
      iApply ("HΦ" with "[] Hparams"). by rewrite i2v_bool_Some.
  Qed.
End Count.
