From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields IndexedFrame SingleFrame Immortal FinalizerCode
  FinalizerTemporary.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record finalizer_symbols := FinalizerSymbols {
  ff_file : loc;
  ff_function : loc;
  ff_message : loc;
  ff_assert : loc;
  ff_read : loc;
  ff_write : loc;
  ff_test : loc;
  ff_start : loc;
  ff_end : loc;
  ff_keep : loc;
  ff_call : loc
}.

Definition from_dealloc_body e :=
  impl_PyObject_CallFinalizerFromDealloc (ff_file e) (ff_function e) (ff_message e)
    (ff_call e) (ff_read e) (ff_assert e) (ff_end e) (ff_start e) (ff_keep e).

Section Call.
  Context `{!refinedcG Σ}.

  Definition from_dealloc_entries api e :=
    (fntbl_entry api (from_dealloc_body e) ∗
     fntbl_entry (ff_read e) impl_Py_REFCNT ∗
     fntbl_entry (ff_write e) (impl_Py_SET_REFCNT (ff_test e)) ∗
     fntbl_entry (ff_start e) (impl__PyObject_ResurrectStart (ff_write e)) ∗
     fntbl_entry (ff_end e) (impl__PyObject_ResurrectEnd (ff_read e) (ff_write e)) ∗
     fntbl_entry (ff_keep e) impl__Py_ResurrectReference)%I.

  (* On this build _Py_ResurrectReference has no Py_TRACE_REFS bookkeeping. *)
  Lemma wp_resurrect_reference api p :
    fntbl_entry api impl__Py_ResurrectReference -∗ WP call_ptr api p {{ _, True }}.
  Proof.
    iIntros "Hfn". iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). done.
  Qed.

  (* Describe the object's actual word after tp_finalize, including any
     retained occurrences. On a zero result deallocation can continue.
     A negative result means a live object, not a pending exception. *)
  Definition resume_finalizer e p (post : Z -> iProp Σ) :=
    (∃ n q, ⌜0 < n <= max_int u32⌝ ∗ ⌜immortal n = false -> q = 1%Qp⌝ ∗
      tests_immortal (ff_test e) p n q ∗ full_count p n q ∗
      (full_count p (after_resurrection n) q -∗
        post (if decide (after_resurrection n = 0) then 0 else -1)))%I.

  Theorem wp_PyObject_CallFinalizerFromDealloc api e p (post : Z -> iProp Σ) :
    from_dealloc_entries api e -∗ tests_immortal (ff_test e) p 0 1 -∗
    full_count p 0 1 -∗
    (full_count p 1 1 -∗ WP call_ptr (ff_call e) p {{ _, resume_finalizer e p post }}) -∗
    WP call_ptr api p {{ r, ∃ status, ⌜val_to_Z r i32 = Some status⌝ ∗ post status }}.
  Proof.
    iIntros "(Hapi & #Hread & #Hwrite & Hstart & Hend & Hkeep) Htest Hzero Hcall".
    iApply (wp_single_frame (from_dealloc_body e) "self" _ _ _ eq_refl eq_refl with "Hapi").
    iIntros (a locals Ha) "Ha Htmp". iDestruct (big_sepL2_nil_inv_r with "Htmp") as %->.
    single_jump. wps_bind.
    iPoseProof (read_nonzero_count _ _ p 0 1 Ha with "Hread") as "#Hnz".
    iApply ("Hnz" with "[$Ha $Hzero]"). iIntros (v Hv) "[Ha Hzero]".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. single_jump. single_jump.
    wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iPoseProof (wp_resurrection_start with "Hstart Hwrite Htest Hzero") as "Hbegin".
    iApply (wp_wand with "Hbegin"). iIntros (u) "Hone".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "(Hcall Hone)"). iIntros (r) "Hresume".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iDestruct "Hresume" as (n q Hn Hq) "(Htest & Hcount & Hnext)".
    wps_bind. iApply wp_right_operand.
    iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iPoseProof (wp_resurrection_end _ _ _ _ _ _ _ Hn Hq with "Hend Hread Hwrite Htest Hcount")
      as "Hend".
    iApply (wp_wand with "Hend"). iIntros (flag) "[%Hflag Hcount]".
    iSpecialize ("Hnext" with "Hcount").
    iApply (wp_int_eq _ _ _ 0 _); [done|exact Hflag|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (decide (after_resurrection n = 0)) as [Hz|Hnz].
    - rewrite (bool_decide_false (after_resurrection n ≠ 0)); last tauto. single_jump. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplit; first done. iExists 0. by iFrame.
    - rewrite (bool_decide_true (after_resurrection n ≠ 0)); last done. single_jump. single_jump.
      wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
      iPoseProof (wp_resurrect_reference _ p with "Hkeep") as "Hnotify".
      iApply (wp_wand with "Hnotify"). iIntros (ignored) "_".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplit; first done. iExists (-1). by iFrame.
  Qed.
End Call.
