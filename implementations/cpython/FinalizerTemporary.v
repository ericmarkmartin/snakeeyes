From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields SequenceCheck Probe Payload Immortal FinalizerCode FinalizerCount.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition count_nonzero (read a : loc) :=
  (size_call_expr read a !={IntOp i64, IntOp i64, i32}
    UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))%E.

Definition after_resurrection n := installed_count n (n - 1).

Section Temporary.
  Context `{!refinedcG Σ}.

  Lemma read_nonzero_count read a p n q :
    has_layout_loc a void* ->
    fntbl_entry read impl_Py_REFCNT -∗
    reads_flag (a ↦ val_of_loc p ∗ full_count p n q) (count_nonzero read a)
      (bool_decide (n ≠ 0)).
  Proof.
    iIntros (Ha) "#Hfn !>". iIntros (Φ) "Hcell HΦ".
    iPoseProof (read_full_refcnt _ p n q with "Hfn") as "#Hread".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hread") as "#Hcall".
    rewrite /count_nonzero. iApply wp_left_operand.
    iApply ("Hcall" with "Hcell"). iIntros (v Hv) "Hcell".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_ne _ _ _ n 0); [done|done|]. iNext.
    iApply ("HΦ" with "[] Hcell"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wp_resurrection_start api write check p :
    fntbl_entry api (impl__PyObject_ResurrectStart write) -∗
    fntbl_entry write (impl_Py_SET_REFCNT check) -∗ tests_immortal check p 0 1 -∗
    full_count p 0 1 -∗ WP call_ptr api p {{ _, full_count p 1 1 }}.
  Proof.
    iIntros "Hfn Hwrite Htest Hcount". iApply (wp_unary with "Hfn").
    iIntros (a Q Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hptr".
    iApply ("Hptr" with "Ha"). iIntros "Ha".
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iPoseProof (wp_Py_SET_REFCNT _ _ _ (i2v 1 i64) 0 1 1 ltac:(done) ltac:(done)
      with "Hwrite Htest Hcount") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hcount".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). done.
  Qed.

  (* Deliberately do not use Py_DECREF. A zero result lets the
     original deallocation continue without reentering tp_dealloc. *)
  Lemma wp_resurrection_end api read write check p n q :
    0 < n <= max_int u32 -> (immortal n = false -> q = 1%Qp) ->
    fntbl_entry api (impl__PyObject_ResurrectEnd read write) -∗
    fntbl_entry read impl_Py_REFCNT -∗ fntbl_entry write (impl_Py_SET_REFCNT check) -∗
    tests_immortal check p n q -∗ full_count p n q -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 =
        Some (bool_to_Z (bool_decide (after_resurrection n ≠ 0)))⌝ ∗
      full_count p (after_resurrection n) q }}.
  Proof.
    iIntros (Hn Hq) "Hfn #Hread Hwrite Htest Hcount". iApply (wp_unary with "Hfn").
    iIntros (a Q Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hptr".
    iApply ("Hptr" with "Ha"). iIntros "Ha".
    iPoseProof (read_full_refcnt _ p n q with "Hread") as "#Hget".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hget") as "#Hcall".
    iApply wp_left_operand. iApply ("Hcall" with "[$Ha $Hcount]").
    iIntros (v Hv) "[Ha Hcount]".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n - 1)); [done|done|done| |].
    { change (-9223372036854775808 <= n - 1 <= 9223372036854775807).
      change (0 < n <= 4294967295) in Hn. lia. }
    iIntros (u Hu). iNext. have Hnew := val_to_of_Z _ _ _ _ Hu.
    iPoseProof (wp_Py_SET_REFCNT _ _ p _ _ _ _ Hnew Hq with "Hwrite Htest Hcount") as "Hset".
    iApply (wp_wand with "Hset"). iIntros (r) "Hcount".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iPoseProof (read_nonzero_count _ a p (after_resurrection n) q Ha with "Hread") as "#Hnz".
    iApply ("Hnz" with "[$Ha $Hcount]"). iIntros (flag Hflag) "[Ha Hcount]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iFrame.
  Qed.
End Temporary.
