From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Branch Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps ProtocolCode Probe.

Local Open Scope string_scope.

Section Tables.
  Context `{!refinedcG Σ}.

  Definition table_view p member layout slot (b : bool) : iProp Σ :=
    (∃ t table (target : option addr), ⌜b = present target⌝ ∗
        object_type p t ∗ ptr_field t struct__typeobject member table ∗
        nullable_method table layout slot target)%I.

  Lemma read_PyMapping_Check api get_type p b :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyMapping_Check get_type) -∗
    reads_flag (table_view p "tp_as_mapping" struct_mapping "mp_subscript" b)
      (call_ptr api p) b.
  Proof.
    iIntros "#Htype #Hfn !>" (Φ) "Hview HΦ".
    iDestruct "Hview" as (t m target ->) "(Hobj & Htable & Hmethod)".
    iDestruct (field_bounds with "Hobj") as "#Hbounds".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (flag_in_bounds with "Hbounds Hlocal") as "#Hnonnull".
    iPoseProof (read_type_member "tp_as_mapping" get_type a p t m
      ltac:(by eexists) Ha with "Htype") as "#Htable_read".
    iPoseProof (flag_guarded_method _ _ _ _ struct_mapping "mp_subscript" target
      ltac:(by eexists) with "[] Htable_read") as "#Hcheck".
    { iApply (flag_access with "[] Hnonnull"). iIntros "!> [[$ Hobj] Hfield]".
      iIntros "Ha". iFrame. }
    iApply ("Hcheck" with "[$Ha $Hobj $Htable $Hmethod]").
    iIntros (v Hv) "(((Ha & Hobj) & Htable) & Hmethod)".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iApply ("HΦ" with "[]"); first done. iExists t, m, target. by iFrame.
  Qed.

  (* The two inlined helpers both cache a table pointer in one local and
     then short-circuit if that pointer is null. *)
  Local Ltac read_table_local get_type p member layout slot :=
    let a := fresh "a" in let tmp := fresh "tmp" in let Ha := fresh "Ha" in
    let Htmp := fresh "Htmp" in let m := fresh "m" in let t := fresh "t" in
    let target := fresh "target" in
    iIntros "#Htype #Hfn !>" (Φ) "Hview HΦ";
    iDestruct "Hview" as (t m target ->) "(Hobj & Htable & Hmethod)";
    iApply (wp_one_local "obj" member with "Hfn"); [done|done|done|];
    iIntros (a tmp Ha) "Ha Htmp";
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=; wps_bind;
    iPoseProof (read_type_member member get_type a p t m ltac:(by eexists)
      Ha with "Htype") as "#Hread";
    iApply ("Hread" with "[$Ha $Hobj $Htable]");
    iIntros "((Ha & Hobj) & Htable)";
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|];
    iIntros (Htmp) "Htmp"; wps_bind;
    iPoseProof (read_local tmp m Htmp) as "#Hlocal";
    iApply (wp_has_method _ _ _ layout slot target _ ltac:(by eexists)
      with "Hlocal Htmp Hmethod"); iIntros "Htmp Hmethod";
    iApply wps_return; iSplitL "Ha"; [by iApply (forget_pointer with "Ha")|];
    iSplitL "Htmp"; [by iApply (forget_pointer with "Htmp")|];
    iApply ("HΦ" with "[]"); [by destruct target|]; iExists t, m, target; by iFrame.

  Lemma read_PyObject_CheckBuffer api get_type p b :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyObject_CheckBuffer get_type) -∗
    reads_flag (table_view p "tp_as_buffer" struct_buffer "bf_getbuffer" b)
      (call_ptr api p) b.
  Proof. read_table_local get_type p "tp_as_buffer" struct_buffer "bf_getbuffer". Qed.

  Lemma read__PyIndex_Check api get_type p b :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl__PyIndex_Check get_type) -∗
    reads_flag (table_view p "tp_as_number" struct_number "nb_index" b)
      (call_ptr api p) b.
  Proof. read_table_local get_type p "tp_as_number" struct_number "nb_index". Qed.

  Lemma read_PyIndex_Check api index get_type p b :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry index (impl__PyIndex_Check get_type) -∗
    fntbl_entry api (impl_PyIndex_Check index) -∗
    reads_flag (table_view p "tp_as_number" struct_number "nb_index" b)
      (call_ptr api p) b.
  Proof.
    iIntros "#Htype #Hindex #Hfn !>" (Φ) "Hview HΦ".
    iPoseProof (read__PyIndex_Check _ _ p b with "Htype Hindex") as "#Hread".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iApply ("Hlocal" with "Ha"). iIntros "Ha".
    iApply ("Hread" with "Hview"). iIntros (v Hv) "Hview".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Hview").
  Qed.
End Tables.
