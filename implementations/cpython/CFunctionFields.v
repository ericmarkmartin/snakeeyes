From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CAPI Require Import Unary Stack Branch MethodDef.
From SnakeEyes.CPython Require Import Fields SequenceCheck BufferFlags CFunctionCode.

Local Open Scope string_scope.

Lemma cfunction_layouts :
  ly_size struct_cfunction = 56%nat /\ ly_size struct_methoddef = 32%nat /\
  offset_of (sl_members struct_cfunction) "m_ml" = Some 16%nat /\
  offset_of (sl_members struct_cfunction) "m_self" = Some 24%nat /\
  offset_of (sl_members struct_methoddef) "ml_meth" = Some 8%nat /\
  offset_of (sl_members struct_methoddef) "ml_flags" = Some 16%nat.
Proof. done. Qed.

Section Fields.
  Context `{!refinedcG Σ} {Fn : Type}.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  Definition method_pointer h ml := ptr_field h struct_cfunction "m_ml" ml.
  Definition self_pointer h p := ptr_field h struct_cfunction "m_self" p.

  (* Opening a registered PyMethodDef supplies a fresh fraction of both
     cells. The original entry and its callback protocol remain shared. *)
  Lemma method_cells ml d :
    method_entry N address code ml d ={⊤}=∗ ▷
      (⌜(address (method_code d)).2 ≠ 0⌝ ∗
       ptr_field ml struct_methoddef "ml_meth" (address (method_code d)) ∗
       int_field ml struct_methoddef "ml_flags" i32 (method_flags d)).
  Proof.
    iIntros "#Hentry". iMod (read_method with "Hentry") as (q) "[Hfields _]".
    iModIntro. iNext.
    iDestruct "Hfields" as (name doc [_ Hnz]) "(#Hb & _ & _ & [%Hfn Hfn] & Hi & _)".
    iDestruct "Hi" as (v [Halign Hv]) "Hi".
    iSplit; first done. iSplitL "Hfn".
    - iFrame "Hb". iSplit; first done. by iExists q.
    - iFrame "Hb". iSplit; first done. iExists q, v. by iFrame.
  Qed.

  Lemma wp_PyCFunction_GET_FUNCTION api h ml d :
    fntbl_entry api impl_PyCFunction_GET_FUNCTION -∗ method_pointer h ml -∗
    method_entry N address code ml d -∗
    WP call_ptr api h {{ v,
      ⌜v = val_of_loc (address (method_code d)) ∧ (address (method_code d)).2 ≠ 0⌝ ∗
      method_pointer h ml }}.
  Proof.
    iIntros "Hapi Hml #Hentry". iMod (method_cells with "Hentry") as "Hcells".
    iApply (wp_pointer_blocks "func" with "Hapi"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
    iNext. iDestruct "Hcells" as "(%Hnz & Hfn & _)".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local _ h Ha) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iPoseProof (read_field _ _ h struct_cfunction "m_ml" ml ltac:(by eexists)
      with "Hcast") as "#Hdef".
    iPoseProof (read_field _ _ ml struct_methoddef "ml_meth" _ ltac:(by eexists)
      with "Hdef") as "#Hcode".
    iApply ("Hcode" with "[$Ha $Hml $Hfn]"). iIntros "[[Ha Hml] _]".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp_PyCFunction_GET_FLAGS api h ml d :
    fntbl_entry api impl_PyCFunction_GET_FLAGS -∗ method_pointer h ml -∗
    method_entry N address code ml d -∗
    WP call_ptr api h {{ v, ⌜val_to_Z v i32 = Some (method_flags d)⌝ ∗ method_pointer h ml }}.
  Proof.
    iIntros "Hapi Hml #Hentry". iMod (method_cells with "Hentry") as "Hcells".
    iApply (wp_pointer_blocks "func" with "Hapi"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
    iNext. iDestruct "Hcells" as "(_ & _ & Hflags)".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local _ h Ha) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iPoseProof (read_field _ _ h struct_cfunction "m_ml" ml ltac:(by eexists)
      with "Hcast") as "#Hdef".
    iApply (read_int_field _ _ ml struct_methoddef "ml_flags" i32 _ _ ltac:(by eexists)
      with "Hdef [$Ha $Hml] Hflags").
    iIntros (v Hv) "[Ha Hml] _". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma static_mask flags :
    Z.land flags 32 = if static_method flags then 32 else 0.
  Proof.
    rewrite /static_method. destruct (Z.testbit flags 5) eqn:Hbit.
    - rewrite -(single_flag flags 5) // /contains_mask bool_decide_eq_true in Hbit. exact Hbit.
    - apply Z.bits_inj. intros i. rewrite Z.land_spec Z.bits_0.
      destruct (decide (5 = i)) as [<-|Hne]; first by rewrite Hbit.
      change (Z.testbit flags i && Z.testbit (2 ^ 5) i = false)%bool.
      by rewrite Z.pow2_bits_false // andb_false_r.
  Qed.

  Definition visible_self h d p :=
    if static_method (method_flags (d : method_def Fn)) then True%I else self_pointer h p.

  (* Static methods short-circuit before the m_self load, even when
     the stored receiver is a live non-null object. *)
  Lemma wp_PyCFunction_GET_SELF api h ml d p :
    fntbl_entry api impl_PyCFunction_GET_SELF -∗ method_pointer h ml -∗
    method_entry N address code ml d -∗ visible_self h d p -∗
    WP call_ptr api h {{ v,
      ⌜v = val_of_loc (if static_method (method_flags d) then NULL_loc else p)⌝ ∗
      method_pointer h ml ∗ visible_self h d p }}.
  Proof.
    iIntros "Hapi Hml #Hentry Hself". iMod (method_cells with "Hentry") as "Hcells".
    iApply (wp_one_local "func_obj" "func" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. iDestruct "Hcells" as "(_ & _ & Hflags)".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local _ h Ha) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    wps_bind. iApply wp_left_operand.
    iPoseProof (read_local _ h Hb) as "#Hcached".
    iPoseProof (read_field _ _ h struct_cfunction "m_ml" ml ltac:(by eexists)
      with "Hcached") as "#Hdef".
    iApply (read_int_field _ _ ml struct_methoddef "ml_flags" i32 _ _ ltac:(by eexists)
      with "Hdef [$Hb $Hml] Hflags").
    iIntros (v Hv) "[Hb Hml] _".
    iApply (wp_int_arithop _ _ _ _ (method_flags d) 32 (Z.land (method_flags d) 32));
      [done|done|done|done|].
    iIntros (r Hr). iNext.
    have Hval := val_to_of_Z _ _ _ _ Hr. rewrite static_mask in Hval.
    iApply (wps_if _ _ _ _ _ _ _ _ Hval).
    rewrite /visible_self. destruct (static_method (method_flags d)).
    - iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
    - iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iPoseProof (read_field _ _ h struct_cfunction "m_self" p ltac:(by eexists)
        with "Hcached") as "#Hselfread".
      iApply ("Hselfread" with "[$Hb $Hself]"). iIntros "[Hb Hself]".
      iApply wps_return. iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Fields.
