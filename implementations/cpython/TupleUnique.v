From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck Payload
  FeatureSizes IndexError Increment Immortal CountWord TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition shared_count api (a : loc) :=
  ((Call (Val api) [@{expr} UnOp (CastOp $ PtrOp) (PtrOp) (use{PtrOp} (Val a)) ])
    !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))%E.

Definition tuple_rejected env count a :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (lacks_feature (idx_feature env) (idx_type env) 26 a) (shared_count count a).

Section Check.
  Context `{!refinedcG Σ}.

  (* This extraction projects the whole count field into PyObject.
     Its ob_type access still uses offset 8, as in the dispatcher. *)
  Lemma read_counted_type api a p t :
    has_layout_loc a void* -> fntbl_entry api impl_Py_TYPE -∗
    reads_ptr (a ↦ val_of_loc p ∗ object_type p t) (receiver_type api a) t.
  Proof.
    iIntros (Ha) "#Hfn !>". iIntros (Φ) "[Ha Htype] HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_unary with "Hfn"). iIntros (b Q Hb) "Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local b p Hb) as "#Harg".
    iPoseProof (read_field _ _ _ struct__object "ob_type" t ltac:(by eexists)
      with "Harg") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Hb $Htype]"). iIntros "[Hb Htype]".
    iApply wps_return. iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply ("HΦ" with "[$Ha $Htype]").
  Qed.

  (* Both halves are needed for Py_REFCNT's signed eight-byte load.
     The low word alone cannot establish a count of one. *)
  Theorem read_Py_REFCNT api p n :
    fntbl_entry api impl_Py_REFCNT -∗
    reads_size (low_count p n ∗ upper_half p) (call_ptr api p) n.
  Proof.
    iIntros "#Hfn !>" (Φ) "[Hlo Hhi] HΦ".
    iAssert (⌜n ∈ u32⌝)%I as %Hn.
    { iDestruct "Hlo" as "(_ & _ & Hlo)". iDestruct "Hlo" as (v q [Hv _]) "_".
      iPureIntro. by eapply val_to_Z_in_range. }
    iDestruct (join_count with "Hlo Hhi") as (q _) "[Hfull Hback]".
    iApply (wp_unary with "Hfn"). iIntros (a Q Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_read_count _ _ _ _ _ Ha with "Ha Hfull"). iIntros (v Hv) "Ha Hfull".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iApply ("HΦ" with "[] [Hfull Hback]"); first done.
    by iApply ("Hback" with "[] [] Hfull").
  Qed.

  Definition counted_tuple p t flags n :=
    (object_type p t ∗ type_flags t flags ∗ low_count p n ∗ upper_half p)%I.

  Definition tuple_guard env count :=
    (fntbl_entry (idx_type env) impl_Py_TYPE ∗
     fntbl_entry (idx_feature env) impl_PyType_HasFeature ∗
     fntbl_entry count impl_Py_REFCNT)%I.

  Lemma read_tuple_guard env count a p t flags n :
    has_layout_loc a void* ->
    tuple_guard env count -∗
    reads_flag (a ↦ val_of_loc p ∗ counted_tuple p t flags n)
      (tuple_rejected env count a) (negb (feature flags (1 ≪ 26)) || bool_decide (n ≠ 1)).
  Proof.
    iIntros (Ha) "(#Htype & #Hfeature & #Hcount)".
    iApply (flag_or with "[] []").
    - iPoseProof (read_counted_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 26 ltac:(done) ltac:(done) ltac:(done)
        with "Hfeature Hget") as "#Hread".
      iPoseProof (flag_negate with "Hread") as "#Hneg".
      iIntros "!>" (Φ) "(Ha & Htypeptr & Hflags & Hlo & Hhi) HΦ".
      iApply ("Hneg" with "[$Ha $Htypeptr $Hflags]"). iIntros (v Hv) "((Ha & Htypeptr) & Hflags)".
      by iApply ("HΦ" with "[] [$Ha $Htypeptr $Hflags $Hlo $Hhi]").
    - iIntros "!>" (Φ) "(Ha & Htypeptr & Hflags & Hlo & Hhi) HΦ".
      rewrite /shared_count. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local a p Ha) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iPoseProof (read_Py_REFCNT _ p n with "Hcount") as "#Hread".
      iApply ("Hread" with "[$Hlo $Hhi]"). iIntros (v Hv) "[Hlo Hhi]".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      iApply (wp_int_ne _ _ _ n 1); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Ha $Htypeptr $Hflags $Hlo $Hhi]"). by rewrite i2v_bool_Some.
  Qed.
End Check.
