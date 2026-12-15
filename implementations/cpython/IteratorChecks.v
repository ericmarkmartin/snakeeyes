From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Branch Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps ProtocolCode Probe.

Local Open Scope string_scope.

Definition live_method (stub : addr) (target : option addr) : bool :=
  if target is Some a then bool_decide (a <> stub) else false.

Lemma heap_loc_eq_functions f g st :
  heap_loc_eq (fn_loc f) (fn_loc g) st = Some (bool_decide (f = g)).
Proof.
  rewrite /heap_loc_eq /fn_loc /NULL_loc.
  do 4 (rewrite bool_decide_false; last naive_solver).
  by rewrite bool_decide_true.
Qed.

Section Iterators.
  Context `{!refinedcG Σ}.

  Lemma flag_not_stub P e target stub :
    reads_ptr P e (fn_loc target) -∗
    reads_flag P (BinOp (NeOp i32) PtrOp PtrOp e (Val (fn_loc stub)))
      (bool_decide (target <> stub)).
  Proof.
    iIntros "#Hread !>" (Φ) "HP HΦ". iApply wp_left_operand.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (target <> stub))) i32)).
    - intros σ result. split.
      + inversion 1; simplify_eq => //.
        revert select (val_to_loc _ = _). revert select (val_to_loc _ = _).
        rewrite !val_to_of_loc. intros [= <-] [= <-].
        revert select (heap_loc_eq _ _ _ = _). rewrite heap_loc_eq_functions. intros [= <-].
        revert select (val_of_Z _ _ _ = _).
        rewrite val_of_Z_bool negb_bool_decide_eq. by intros [= <-].
      + intros ->. eapply CmpOpPP;
          [apply val_to_of_loc|apply val_to_of_loc|apply heap_loc_eq_functions| |apply val_of_Z_bool].
        by rewrite negb_bool_decide_eq.
    - iNext. iApply ("HΦ" with "[] HP"). by rewrite i2v_bool_Some.
  Qed.

  Definition not_stub e stub := BinOp (NeOp i32) PtrOp PtrOp e (Val (fn_loc stub)).

  Lemma flag_next P e target stub :
    reads_ptr P e (pointer target) -∗
    reads_flag P (LogicalAnd (IntOp i32) (IntOp i32) i32 (nonnull e) (not_stub e stub))
      (live_method stub target).
  Proof.
    iIntros "#Hread".
    replace (live_method stub target) with
      (present target && live_method stub target) by (destruct target; done).
    iApply (flag_and with "[] []"); first by iApply (flag_function with "Hread").
    iIntros "!> %H". destruct target; last discriminate.
    by iApply (flag_not_stub with "Hread").
  Qed.

  Lemma flag_async_next P e l sl name target stub :
    is_Some (index_of (sl_members sl) name) ->
    reads_ptr P e l -∗
    reads_flag (P ∗ nullable_method l sl name target)
      (LogicalAnd (IntOp i32) (IntOp i32) i32 (has_method sl name e)
        (not_stub (use{PtrOp} (e at{sl} name))%E stub))
      (live_method stub target).
  Proof.
    intros Hname. iIntros "#Htable".
    replace (live_method stub target) with
      (present target && live_method stub target) by (destruct target; done).
    iApply (flag_and with "[] []"); first by iApply (flag_method with "Htable").
    iIntros "!> %H". destruct target as [f|]; last discriminate.
    iPoseProof (read_field _ _ _ sl name (fn_loc f) Hname with "Htable") as "#Hfield".
    iPoseProof (flag_not_stub _ _ _ stub with "Hfield") as "#Hnext".
    iApply (flag_access with "[] Hnext").
    iIntros "!> [$ Hmethod]". iDestruct "Hmethod" as "[%Hnull|$]".
    - naive_solver.
    - iIntros "[$ Hptr]". by iRight.
  Qed.

  Definition iterator_fields p t target : iProp Σ :=
    (object_type p t ∗ ptr_field t struct__typeobject "tp_iternext" (pointer target))%I.

  Definition iterator_view p stub (b : bool) : iProp Σ :=
    (∃ t target, ⌜b = live_method stub target⌝ ∗ iterator_fields p t target)%I.

  Definition async_iterator_view p stub (b : bool) : iProp Σ :=
    (∃ t m target, ⌜b = live_method stub target⌝ ∗
       object_type p t ∗ ptr_field t struct__typeobject "tp_as_async" m ∗
       nullable_method m struct_asynchronous "am_anext" target)%I.

  Lemma read_PyIter_Check_at api get_type stub p t target :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyIter_Check get_type (fn_loc stub)) -∗
    reads_flag (iterator_fields p t target) (call_ptr api p) (live_method stub target).
  Proof.
    iIntros "#Htype #Hfn !>" (Φ) "[Hobj Hslot] HΦ".
    iApply (wp_one_local "obj" "tp" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iApply ("Hget" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iPoseProof (read_local tmp t Htmp) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_iternext" (pointer target)
      ltac:(by eexists) with "Hlocal") as "#Hread".
    iPoseProof (flag_next _ _ target stub with "Hread") as "#Hcheck".
    iApply ("Hcheck" with "[$Htmp $Hslot]"). iIntros (v Hv) "[Htmp Hslot]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp").
    by iApply ("HΦ" with "[] [$Hobj $Hslot]").
  Qed.

  Lemma read_PyIter_Check api get_type stub p b :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyIter_Check get_type (fn_loc stub)) -∗
    reads_flag (iterator_view p stub b) (call_ptr api p) b.
  Proof.
    iIntros "#Htype #Hfn !>" (Φ) "Hview HΦ".
    iDestruct "Hview" as (t target ->) "Hfields".
    iPoseProof (read_PyIter_Check_at _ _ _ p t target with "Htype Hfn") as "#Hcheck".
    iApply ("Hcheck" with "Hfields"). iIntros (v Hv) "Hfields".
    iApply ("HΦ" with "[]"); first done. iExists t, target. by iFrame.
  Qed.

  Lemma read_PyAIter_Check api get_type stub p b :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyAIter_Check get_type (fn_loc stub)) -∗
    reads_flag (async_iterator_view p stub b) (call_ptr api p) b.
  Proof.
    iIntros "#Htype #Hfn !>" (Φ) "Hview HΦ".
    iDestruct "Hview" as (t m target ->) "(Hobj & Htable & Hslot)".
    iApply (wp_one_local "obj" "tp" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iApply ("Hget" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iPoseProof (read_local tmp t Htmp) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_as_async" m
      ltac:(by eexists) with "Hlocal") as "#Hread".
    iPoseProof (flag_async_next _ _ _ struct_asynchronous "am_anext" target stub
      ltac:(by eexists) with "Hread") as "#Hcheck".
    iApply ("Hcheck" with "[$Htmp $Htable $Hslot]"). iIntros (v Hv) "((Htmp & Htable) & Hslot)".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp").
    iApply ("HΦ" with "[]"); first done. iExists t, m, target. by iFrame.
  Qed.
End Iterators.
