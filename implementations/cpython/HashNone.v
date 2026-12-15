From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields BufferMethods TruthDispatch TypeChecks TypeOps
  CFunctionClass ReferenceTemps HashDispatch HashSlotFrame.

Local Open Scope string_scope.

Definition none_test env f :=
  BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (hs_func f)))%E (AddrOf (Val (hs_none env))).

Definition after_lookup env f :=
  (if{IntOp i32, Some "#1"}: none_test env f then Goto "#17" else Goto "#21")%E.

Section NoneTest.
  Context `{!refinedcG Σ}.

  Lemma wps_hash_null env f p Φ :
    has_layout_loc (hs_self f) void* -> has_layout_loc (hs_func f) void* ->
    hs_self f ↦ val_of_loc p -∗ hs_func f ↦ val_of_loc NULL_loc -∗ slot_scratch f -∗
    hs_result f ↦|void*| -∗ hs_value f ↦|it_layout ssize_t| -∗
    WP call_ptr (hash_missing (hs_dispatch env)) p {{ Φ }} -∗
    WPs Goto "#1" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hscratch Hr Hh Hmiss". hash_slot_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
    rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    hash_slot_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hmiss"). iIntros (v) "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wps_absent_hash env f p Φ :
    has_layout_loc (hs_self f) void* -> has_layout_loc (hs_func f) void* ->
    loc_in_bounds (hs_none env) 0 -∗
    hs_self f ↦ val_of_loc p -∗ hs_func f ↦ val_of_loc NULL_loc -∗ slot_scratch f -∗
    hs_result f ↦|void*| -∗ hs_value f ↦|it_layout ssize_t| -∗
    WP call_ptr (hash_missing (hs_dispatch env)) p {{ Φ }} -∗
    WPs after_lookup env f {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "#Hnone Ha Hb Hscratch Hr Hh Hmiss".
    rewrite /after_lookup /none_test /AddrOf. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_null_left with "[]"); first by iApply wp_if_precond_alloc.
    iDestruct (loc_in_bounds_has_alloc_id with "Hnone") as %[id Hid].
    rewrite bool_decide_false; last by intros Heq; rewrite Heq in Hid.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. hash_slot_jump.
    by iApply (wps_hash_null with "Ha Hb Hscratch Hr Hh Hmiss").
  Qed.

  (* Py_CLEAR(func) stores NULL before the target's destructor runs. *)
  Lemma wps_clear_hash_target env f p fn Φ :
    has_layout_loc (hs_self f) void* -> has_layout_loc (hs_func f) void* ->
    hs_self f ↦ val_of_loc p -∗ hs_func f ↦ val_of_loc fn -∗ slot_scratch f -∗
    hs_result f ↦|void*| -∗ hs_value f ↦|it_layout ssize_t| -∗
    WP call_ptr (hs_decref env) fn {{ _,
      WP call_ptr (hash_missing (hs_dispatch env)) p {{ Φ }} }} -∗
    WPs Goto "#17" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb (Ho & Hu & Hd) Hr Hh Hdrop". hash_slot_jump. hash_slot_jump.
    iApply (wps_save_ref _ _ _ _ _ _ _ Hb with "Hd Ho Hb"). iIntros (Ho Hd) "Hd Ho Hb".
    iApply (wps_replace_ref _ _ _ _ _ _ _ Hd Hb with "Hd Hb"); first apply val_of_loc_n_length.
    iIntros "Hd Hb".
    iApply (wps_release_local _ _ _ _ _ _ _ Ho with "Ho Hdrop"). iIntros "Ho Hmiss".
    hash_slot_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done. hash_slot_jump.
    by iApply (wps_hash_null with "Ha Hb [$Ho $Hu $Hd] Hr Hh Hmiss").
  Qed.

  Lemma wps_present_hash env f fn R Φ :
    has_layout_loc (hs_func f) void* ->
    valid_pointer R fn -∗ valid_pointer R (hs_none env) -∗
    hs_func f ↦ val_of_loc fn -∗ R -∗
    (hs_func f ↦ val_of_loc fn -∗ R -∗
      WPs Goto (if same_type fn (hs_none env) then "#17" else "#2")
        {{ slot_blocks env f, slot_post f Φ }}) -∗
    WPs after_lookup env f {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hb) "#Hfn #Hnone Hb HR Hnext".
    iAssert (loc_in_bounds fn 0) as "#Hbounds". { iDestruct ("Hfn" with "HR") as "[$ _]". }
    iPoseProof (read_local _ fn Hb) as "#Hlocal".
    iAssert (reads_ptr emp (AddrOf (Val (hs_none env))) (hs_none env)) as "#Hglobal".
    { iIntros "!>" (Ψ) "_ H". rewrite /AddrOf. iApply @wp_value. by iApply "H". }
    iPoseProof (read_type_equal with "Hfn Hnone Hlocal Hglobal") as "#Htest".
    rewrite /after_lookup. wps_bind. iApply ("Htest" with "[$Hb $HR]").
    iIntros (u Hu) "(Hb & _ & HR)". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    destruct (same_type fn (hs_none env)); first by iApply ("Hnext" with "Hb HR").
    hash_slot_jump. hash_slot_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_pointer_null with "[]"); first by iApply wp_if_precond_alloc.
    iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[id Hid].
    rewrite bool_decide_false; last by intros ->.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. hash_slot_jump.
    by iApply ("Hnext" with "Hb HR").
  Qed.
End NoneTest.
