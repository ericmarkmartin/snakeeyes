From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields SequenceCheck Thread GCInterpreter ThreadGet ThreadInfoCode.

Local Open Scope string_scope.

Lemma public_state_layout :
  ly_size struct__ts = 312%nat /\
  offset_of (sl_members struct__ts) "interp" = Some 16%nat /\
  offset_of (sl_members struct__ts) "id" = Some 224%nat /\
  Z.of_nat (ly_size struct__is) = 194984%Z /\
  (Z.of_nat <$> offset_of (sl_members struct__is) "id") = Some 7272%Z.
Proof. vm_compute. done. Qed.

Section Fields.
  Context `{!refinedcG Σ}.

  Definition state_id t n := int_field t struct__ts "id" u64 n.
  Definition interp_id i n := int_field i struct__is "id" i64 n.

  Lemma read_state_owner a t i :
    has_layout_loc a void* ->
    ⊢ reads_ptr (a ↦ val_of_loc t ∗ interpreter_field t i)
      (use{PtrOp} ((!{PtrOp} (Val a)) at{struct__ts} "interp"))%E i.
  Proof.
    intros Ha. iApply read_field; first by eexists. by iApply read_local.
  Qed.

  Lemma wp_PyThreadState_GetInterpreter api t i :
    fntbl_entry api impl_PyThreadState_GetInterpreter -∗ interpreter_field t i -∗
    WP call_ptr api t {{ v, ⌜v = val_of_loc i⌝ ∗ interpreter_field t i }}.
  Proof.
    iIntros "Hfn Hi". iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_state_owner _ t i Ha) as "#Hread".
    iApply ("Hread" with "[$Ha $Hi]"). iIntros "[Ha Hi]". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp_PyThreadState_GetID api t n :
    fntbl_entry api impl_PyThreadState_GetID -∗ state_id t n -∗
    WP call_ptr api t {{ v, ⌜val_to_Z v u64 = Some n⌝ ∗ state_id t n }}.
  Proof.
    iIntros "Hfn Hn". iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local _ t Ha) as "#Hread".
    iApply (read_int_field _ _ _ struct__ts "id" u64 n _ ltac:(by eexists)
      with "Hread Ha Hn"). iIntros (v Hv) "Ha Hn". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp_PyInterpreterState_GetID api exc msg set i n :
    fntbl_entry api (impl_PyInterpreterState_GetID exc msg set) -∗ interp_id i n -∗
    WP call_ptr api i {{ v, ⌜val_to_Z v i64 = Some n⌝ ∗ interp_id i n }}.
  Proof.
    iIntros "Hfn Hn".
    iAssert (loc_in_bounds i 0) as "#Hi".
    { iDestruct "Hn" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wp_pointer_blocks "interp" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha".
    iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hi"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    do 2 (iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext];
      rewrite /subst_stmt /subst_l /subst /=).
    wps_bind. iPoseProof (read_local _ i Ha) as "#Hread".
    iApply (read_int_field _ _ _ struct__is "id" i64 n _ ltac:(by eexists)
      with "Hread Ha Hn"). iIntros (v Hv) "Ha Hn". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Fields.
