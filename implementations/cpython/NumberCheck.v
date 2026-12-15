From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Binary Branch Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps TruthDispatch ProtocolCode Probe TypeChecks.

Local Open Scope string_scope.

Definition number_slot (tmp : loc) name :=
  nonnull (use{PtrOp} ((use{PtrOp} (Val tmp)) at{struct_number} name))%E.

Definition number_slots_expr tmp :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (LogicalOr (IntOp i32) (IntOp i32) i32 (number_slot tmp "nb_index") (number_slot tmp "nb_int"))
    (number_slot tmp "nb_float").

Section Number.
  Context `{!refinedcG Σ}.

  Definition conversion_fields m i j k : iProp Σ :=
    (ptr_field m struct_number "nb_index" (pointer i) ∗
     ptr_field m struct_number "nb_int" (pointer j) ∗
     ptr_field m struct_number "nb_float" (pointer k))%I.

  Lemma read_number_slots tmp m i j k :
    has_layout_loc tmp void* ->
    ⊢ reads_flag (tmp ↦ val_of_loc m ∗ conversion_fields m i j k)
        (number_slots_expr tmp) (present i || present j || present k).
  Proof.
    intros Htmp. iPoseProof (read_local tmp m Htmp) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct_number "nb_index" (pointer i)
      ltac:(by eexists) with "Hlocal") as "#Hindex".
    iPoseProof (read_field _ _ _ struct_number "nb_int" (pointer j)
      ltac:(by eexists) with "Hlocal") as "#Hint".
    iPoseProof (read_field _ _ _ struct_number "nb_float" (pointer k)
      ltac:(by eexists) with "Hlocal") as "#Hfloat".
    rewrite /number_slots_expr /number_slot.
    iApply (flag_or with "[] []"); first iApply (flag_or with "[] []").
    - iPoseProof (flag_function _ _ i with "Hindex") as "#Htest".
      iApply (flag_access with "[] Htest").
      iIntros "!> ($ & $ & H1 & H2)". iIntros "[$ $]". iFrame.
    - iPoseProof (flag_function _ _ j with "Hint") as "#Htest".
      iApply (flag_access with "[] Htest").
      iIntros "!> ($ & H1 & $ & H2)". iIntros "[$ $]". iFrame.
    - iPoseProof (flag_function _ _ k with "Hfloat") as "#Htest".
      iApply (flag_access with "[] Htest").
      iIntros "!> ($ & H1 & H2 & $)". iIntros "[$ $]". iFrame.
  Qed.

  Definition test_family_expr (check a base : loc) : expr :=
    Call (Val check) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E; Val base ].

  Definition number_expr (tmp a check base : loc) :=
    LogicalOr (IntOp i32) (IntOp i32) i32 (number_slots_expr tmp) (test_family_expr check a base).

  (* The type test appears after the three slot checks. We require no
     subtype evidence on paths which short-circuit before the type test. *)
  Definition complex_case (found : bool) t base subtype family : iProp Σ :=
    if found then True%I else family_view t base subtype family.

  Lemma read_number_alternatives a tmp p t m i j k check base subtype is_type get_type family :
    has_layout_loc a void* -> has_layout_loc tmp void* ->
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry is_type (impl_Py_IS_TYPE get_type) -∗
    fntbl_entry check (impl_PyObject_TypeCheck subtype is_type get_type) -∗
    reads_flag ((tmp ↦ val_of_loc m ∗ conversion_fields m i j k) ∗
      a ↦ val_of_loc p ∗ object_type p t ∗
      complex_case (present i || present j || present k) t base subtype family)
      (number_expr tmp a check base) (present i || present j || present k || family).
  Proof.
    iIntros (Ha Htmp) "#Htype #His #Hcheck". rewrite /number_expr.
    iApply (flag_or_if with "[] []").
    - iPoseProof (read_number_slots tmp m i j k Htmp) as "#Hslots".
      iApply (flag_access with "[] Hslots"). iIntros "!> [$ H]". iIntros "Hr". iFrame.
    - iIntros "!> %H". rewrite /complex_case H.
      iPoseProof (read_PyObject_TypeCheck _ _ _ _ p t base family
        with "Htype His Hcheck") as "#Hfamily".
      iPoseProof (read_local a p Ha) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Harg".
      iIntros "!>" (Φ) "(Hslots & Ha & Hobj & Hfamily_view) HΦ".
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Harg" with "Ha"). iIntros "Ha". iApply @wp_value.
      iApply ("Hfamily" with "[$Hobj $Hfamily_view]"). iIntros (v Hv) "[Hobj Hfamily_view]".
      by iApply ("HΦ" with "[] [$Hslots $Ha $Hobj $Hfamily_view]").
  Qed.

  Definition number_view p base subtype (has : capability -> bool) : iProp Σ :=
    (∃ t m, object_type p t ∗ ptr_field t struct__typeobject "tp_as_number" m ∗
      (⌜m = NULL_loc /\ has IndexSlot = false /\ has IntSlot = false /\
        has FloatSlot = false /\ has ComplexFamily = false⌝ ∨
       ∃ i j k, ⌜has IndexSlot = present i /\ has IntSlot = present j /\ has FloatSlot = present k⌝ ∗
         conversion_fields m i j k ∗
         complex_case (present i || present j || present k) t base subtype (has ComplexFamily)))%I.

  Lemma read_PyNumber_Check api get_type check is_type subtype base p has :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry is_type (impl_Py_IS_TYPE get_type) -∗
    fntbl_entry check (impl_PyObject_TypeCheck subtype is_type get_type) -∗
    fntbl_entry api (impl_PyNumber_Check base check get_type) -∗
    reads_flag (number_view p base subtype has) (call_ptr api p) (supports CheckNumber has).
  Proof.
    iIntros "#Htype #His #Hcheck #Hfn !>" (Φ) "Hview HΦ".
    iDestruct "Hview" as (t m) "(Hobj & Htable & Hfields)".
    iDestruct (field_bounds with "Hobj") as "#Hbounds".
    iApply (wp_one_local "o" "nb" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha". iApply (wp_test_nonnull with "Hbounds").
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    do 2 (iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext;
      rewrite /subst_stmt /subst_l /subst /=]).
    wps_bind. iPoseProof (read_type_member "tp_as_number" get_type a p t m
      ltac:(by eexists) Ha with "Htype") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj $Htable]"). iIntros "((Ha & Hobj) & Htable)".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iPoseProof (read_local tmp m Htmp) as "#Hnb".
    rewrite /LogicalAnd. iDestruct "Hfields" as "[%Hnone|Hslots]".
    - destruct Hnone as (-> & Hi & Hj & Hk & Hc).
      iPoseProof (flag_function _ _ None with "Hnb") as "#Hnull".
      iApply (flag_branch with "Hnull Htmp"). iIntros "Htmp".
      iApply @wp_value. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp").
      iApply ("HΦ" with "[]"). { by rewrite /supports Hi Hj Hk Hc. }
      iExists t, NULL_loc. iFrame. iLeft. done.
    - iDestruct "Hslots" as (i j k (Hi & Hj & Hk)) "[Hslots Hfamily]".
      iAssert (loc_in_bounds m 0) as "#Hm".
      { iDestruct "Hslots" as "[H _]". by iApply (field_bounds with "H"). }
      iPoseProof (flag_in_bounds with "Hm Hnb") as "#Hnonnull".
      iApply (flag_branch with "Hnonnull Htmp"). iIntros "Htmp".
      iPoseProof (read_number_alternatives a tmp p t m i j k _ base _ _ _
        (has ComplexFamily) Ha Htmp with "Htype His Hcheck") as "#Htest".
      iApply (flag_branch with "Htest [$Htmp $Hslots $Ha $Hobj $Hfamily]").
      iIntros "((Htmp & Hslots) & Ha & Hobj & Hfamily)".
      rewrite !Bool.orb_assoc Hi Hj Hk.
      destruct (present i || present j || present k || has ComplexFamily).
      all: iApply @wp_value; iApply wps_return;
        iSplitL "Ha"; [by iApply (forget_pointer with "Ha")|];
        iSplitL "Htmp"; [by iApply (forget_pointer with "Htmp")|];
        iApply ("HΦ" with "[]"); [done|];
        iExists t, m; iFrame "Hobj Htable"; iRight; iExists i, j, k; by iFrame.
  Qed.
End Number.
