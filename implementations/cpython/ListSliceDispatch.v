From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Slices Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck TruthOps
  GCLinkControls ListSliceCode ListSliceFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition slice_invoke (api : loc) f (cast : bool) :=
  let self := (use{PtrOp} (Val (sf_self f)))%E in
  Call (Val api) [if cast then UnOp (CastOp PtrOp) PtrOp self else self;
    (use{IntOp i64} (Val (sf_low f)))%E; (use{IntOp i64} (Val (sf_high f)))%E;
    (use{PtrOp} (Val (sf_input f)))%E].

Section Dispatch.
  Context `{!refinedcG Σ}.

  Lemma wp_slice_invoke api f cast p iv jv i j Φ :
    slice_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    slice_args_at f p iv jv -∗ WP slice_call api p iv jv {{ Φ }} -∗
    WP slice_invoke api f cast {{ v, slice_closed f ∗ Φ v }}.
  Proof.
    iIntros (Hlayout Hi Hj) "(Ha & Hb & Hc & Hd) Hcall".
    destruct Hlayout as [Ha [Hb [Hc Hd]]].
    set self := (use{PtrOp} (Val (sf_self f)))%E.
    iPoseProof (read_local _ p Ha) as "#Hself".
    iAssert (reads_ptr (sf_self f ↦ val_of_loc p)
      (if cast then UnOp (CastOp PtrOp) PtrOp self else self) p)%I as "#Hread".
    { destruct cast; last done. by iApply read_cast. }
    rewrite /slice_invoke. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc".
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_wand with "Hcall"). iIntros (v) "$".
    by iApply (close_slice_args f p _ _ _ _ ltac:(done) Hi Hj with "[$Ha $Hb $Hc $Hd]").
  Qed.

  Local Ltac dispatch_jump :=
    iApply wps_goto;
      [rewrite /slice_blocks lookup_fmap /=; done|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  (* A null replacement is distinct from the receiver and stops
     short of the exact-list check on the second branch. *)
  Lemma wp_slice_assign_delete e p iv jv i j Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry (sl_assign e) (slice_assign e) -∗ loc_in_bounds p 0 -∗
    WP slice_call (sl_locked e) p iv jv {{ slice_status Φ }} -∗
    WP slice_call (sl_assign e) p iv jv {{ Φ }}.
  Proof.
    iIntros (Hi Hj) "Hfn #Hp Hcall".
    iApply (wp_slice_frame (slice_assign e) _ _ _ _ _ _ _ eq_refl eq_refl Hi Hj with "Hfn").
    iIntros (f locals Hlayout) "(Ha & Hb & Hc & Hd) Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|copy [|ret [|n [|? ?]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hcopy & Hret & Hn & _)".
    destruct Hlayout as [Ha [Hb [Hc Hd]]].
    dispatch_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    dispatch_jump. wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
    rewrite bool_decide_false; last by intros H; apply H.
    rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 0); first done.
    iApply @wp_value. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    dispatch_jump. wps_bind.
    iApply (wp_wand with "[Ha Hb Hc Hd Hcall]").
    { by iApply (wp_slice_invoke _ f false _ _ _ _ _ _ ltac:(done) Hi Hj
        with "[$Ha $Hb $Hc $Hd] Hcall"). }
    iIntros (v) "[Hargs Hstatus]". iDestruct "Hstatus" as (z Hv) "HΦ".
    iApply (wps_store _ _ _ (IntOp i32) with "Hret"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hret) "Hret". dispatch_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hret Hv with "Hret"). iIntros "Hret". iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Hret Hv with "Hret") as "Hret".
    rewrite /slice_post /slice_locals /=. by iFrame.
  Qed.

  Definition slice_dispatch e api :=
    (fntbl_entry api (slice_entry e) ∗ fntbl_entry (sl_assign e) (slice_assign e) ∗
      fntbl_entry (sl_get_type e) impl_Py_TYPE ∗ fntbl_entry (sl_feature e) impl_PyType_HasFeature)%I.

  Theorem wp_PyList_SetSlice_delete e api p t flags iv jv i j Φ :
    feature flags (1 ≪ 25) = true -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    slice_dispatch e api -∗ object_type p t -∗ type_flags t flags -∗
    (object_type p t -∗ type_flags t flags -∗
      WP slice_call (sl_locked e) p iv jv {{ slice_status Φ }}) -∗
    WP slice_call api p iv jv {{ Φ }}.
  Proof.
    iIntros (Hflag Hi Hj) "(Hapi & Hassign & Htype & Hfeature) Hp Hflags Hnext".
    iApply (wp_slice_frame (slice_entry e) _ _ _ _ _ _ _ eq_refl eq_refl Hi Hj with "Hapi").
    iIntros (f locals Hlayout) "(Ha & Hb & Hc & Hd) Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    destruct Hlayout as [Ha [Hb [Hc Hd]]].
    iPoseProof (read_receiver_type _ _ p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hget") as "#Hread".
    dispatch_jump. wps_bind. iApply wp_right_operand.
    iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    rewrite Hflag in Hv. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. dispatch_jump. dispatch_jump.
    iPoseProof (field_bounds with "Hp") as "#Hbound".
    iPoseProof (wp_slice_assign_delete _ _ _ _ _ _ _ Hi Hj with "Hassign Hbound (Hnext Hp Hflags)")
      as "Hcall".
    wps_bind. iApply (wp_wand with "[Ha Hb Hc Hd Hcall]").
    { by iApply (wp_slice_invoke _ f true _ _ _ _ _ _ ltac:(done) Hi Hj
        with "[$Ha $Hb $Hc $Hd] Hcall"). }
    iIntros (r) "[Hargs HΦ]". iApply wps_return. rewrite /slice_post /slice_locals /=. by iFrame.
  Qed.
End Dispatch.
