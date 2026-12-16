From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Nullary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields TypeChecks Thread GCInterpreter ThreadGetCode.

Local Open Scope string_scope.

Section Get.
  Context `{!refinedcG Σ}.

  (* Reading TLS alone does not imply attachment. The checked getter
     also needs a live thread-state address to discharge the guard. *)
  Lemma wp_PyThreadState_GetUnchecked api fast tls t :
    fntbl_entry api (impl_PyThreadState_GetUnchecked fast) -∗
    fntbl_entry fast (impl_current_fast_get tls) -∗
    thread_cell tls t -∗
    WP Call (Val api) [] {{ v, ⌜v = val_of_loc t⌝ ∗ thread_cell tls t }}.
  Proof.
    iIntros "Hfn Hfast Htls". iApply (wp_forward_nullary with "Hfn").
    iPoseProof (gc_thread_get _ _ t with "Hfast") as "#Hget".
    iApply ("Hget" $! tt None with "Htls"). by iIntros "$".
  Qed.

  Lemma wp_ensure_thread api msg fatal name t :
    fntbl_entry api (impl__Py_EnsureFuncTstateNotNULL msg fatal) -∗
    loc_in_bounds t 0 -∗
    WP call_pair api name t {{ _, True }}.
  Proof.
    iIntros "Hfn #Ht".
    iApply (wp_type_pair_named "func" "tstate" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Ht"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb"). done.
  Qed.

  Definition checked_thread fast ensure tls : iProp Σ :=
    (fntbl_entry fast (impl_current_fast_get tls) ∗
     ∃ msg fatal, fntbl_entry ensure (impl__Py_EnsureFuncTstateNotNULL msg fatal))%I.

  Lemma wps_checked_thread fast ensure (name : loc) tls t a s blocks Φ :
    checked_thread fast ensure tls -∗ loc_in_bounds t 0 -∗
    thread_cell tls t -∗ a ↦|void*| -∗
    (⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc t -∗ thread_cell tls t -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (Val a <-{PtrOp} Call (Val fast) [];
      expr: Call (Val ensure) [Val name; use{PtrOp} (Val a)]; s) {{ blocks, Φ }}.
  Proof.
    iIntros "(Hfast & %msg & %fatal & Hensure) #Ht Hcell Ha Hnext".
    iPoseProof (gc_thread_get _ _ t with "Hfast") as "#Hget".
    iApply (wps_get_thread _ _ _ tt None with "Hget Hcell Ha"). iIntros (Ha) "Ha Hcell".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_ensure_thread _ _ _ name t with "Hensure Ht") as "H".
    iApply (wp_wand with "H"). iIntros (v) "_".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "[] Ha Hcell").
  Qed.

  Definition current_entries api tls :=
    (∃ name ensure fast, fntbl_entry api (impl_PyThreadState_Get name ensure fast) ∗
       checked_thread fast ensure tls)%I.

  Theorem wp_PyThreadState_Get api tls t :
    current_entries api tls -∗ loc_in_bounds t 0 -∗ thread_cell tls t -∗
    WP Call (Val api) [] {{ v, ⌜v = val_of_loc t⌝ ∗ thread_cell tls t }}.
  Proof.
    iIntros "(%name & %ensure & %fast & Hfn & Hcheck) #Ht Hcell".
    iApply (wp_thread_frame with "Hfn"); [done|done|done|].
    iIntros (a) "Ha". iApply wps_goto; [by rewrite /thread_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_checked_thread with "Hcheck Ht Hcell Ha"). iIntros (Ha) "Ha Hcell".
    wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Get.
