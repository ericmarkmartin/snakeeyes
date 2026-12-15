From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListWrite
  ListResizeFrame ListSlots ListClearCode MemoryGC SizeDispatch Probe SequenceCheck
  ListSliceFrame ListClearFrame ListClearLoop ListClear.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition clear_public s :=
  impl_PyList_Clear (sl_file s) (sl_feature s) (sl_get_type s) (sl_bad s) (sl_clear s).

Section Public.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition clear_public_entries s c api : iProp Σ :=
    (fntbl_entry api (clear_public s) ∗ fntbl_entry (sl_get_type s) impl_Py_TYPE ∗
      fntbl_entry (sl_feature s) impl_PyType_HasFeature ∗ clear_entries c (sl_clear s))%I.

  (* This CPython-specific function exposes the same list_clear that
     handles a deletion emptying the list in PyList_SetSlice. *)
  Theorem wp_PyList_Clear s c api p t flags base xs cap (R : iProp Σ) :
    feature flags (1 ≪ 25) = true ->
    clear_public_entries s c api -∗ free_api (aligned_ticket token) MemDomain (cl_mem_free c) -∗
    object_type p t -∗ type_flags t flags -∗
    list_header p base (length xs) cap -∗ list_slots token base xs cap -∗
    (object_type p t -∗ type_flags t flags -∗
      list_header p NULL_loc 0 0 ={⊤}=∗ clear_drops c (rev xs) R) -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ R }}.
  Proof.
    iIntros (Hflag) "(Hfn & Htype & Hfeature & Hclear) Hmem Hp Hflags Hheader Hslots Hnext".
    iApply (wp_pointer_blocks "self" with "Hfn"); try done.
    iIntros (a Ha) "Ha".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hget") as "#Hread".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_right_operand.
    iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    rewrite Hflag in Hv. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hself".
    iPoseProof (read_cast with "Hself") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (wp_list_clear token c _ _ _ _ _ R
      with "Hclear Hmem Hheader Hslots (Hnext Hp Hflags)") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Public.
