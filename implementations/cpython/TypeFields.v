From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch TypeInfo.
From SnakeEyes.CPython Require Import Fields TypeChecks SequenceCheck TypeDataCode TypeAlignment.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition base_measure (align a : loc) :=
  Call (Val align) [@{expr} use{IntOp i64}
    ((!{PtrOp} ((!{PtrOp} (Val a)) at{struct__typeobject} "tp_base")) at{struct__typeobject} "tp_basicsize") ]%E.

Section Fields.
  Context `{!refinedcG Σ}.

  Definition measured_size h bytes := int_field h struct__typeobject "tp_basicsize" i64 bytes.

  Definition measured_base h bytes : iProp Σ :=
    (⌜alignable bytes⌝ ∗ ∃ base, ptr_field h struct__typeobject "tp_base" base ∗
     measured_size base bytes)%I.

  Lemma wp_base_measure align a h bytes (Φ : val -> iProp Σ) :
    has_layout_loc a void* ->
    fntbl_entry align impl__align_up -∗ a ↦ val_of_loc h -∗ measured_base h bytes -∗
    (∀ v, ⌜val_to_Z v i64 = Some (padded type_alignment bytes)⌝ -∗
      a ↦ val_of_loc h -∗ measured_base h bytes -∗ Φ v) -∗
    WP base_measure align a {{ Φ }}.
  Proof.
    iIntros (Ha) "Hfn Ha [%Hsize H] Hnext".
    iDestruct "H" as (base) "[Hbase Hsize]".
    rewrite /base_measure. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ h Ha) as "#Hread".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_base" base
      ltac:(by eexists) with "Hread") as "#Hparent".
    iApply (read_int_field _ _ _ struct__typeobject "tp_basicsize" i64 bytes _
      ltac:(by eexists) with "Hparent [$Ha $Hbase] Hsize").
    iIntros (v Hv) "[Ha Hbase] Hsize".
    iPoseProof (wp_align_up _ _ _ Hv Hsize with "Hfn") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "%Hu".
    iApply ("Hnext" with "[//] Ha"). iSplit; first done. iExists base. by iFrame.
  Qed.

  Definition instance_space p ext :=
    loc_in_bounds p (Z.to_nat (extended_size type_alignment ext)).

  Lemma data_bounds p ext :
    instance_space p ext -∗ loc_in_bounds (p +ₗ data_offset type_alignment ext) 0.
  Proof.
    iIntros "#Hbound".
    have Hb := base_valid ext.
    have Hoffset := padded_bounds type_alignment (base_size ext) ltac:(done).
    have Hsize := padded_bounds type_alignment (requested ext) ltac:(done).
    have Hreq := requested_valid ext.
    iApply (loc_in_bounds_offset with "Hbound"); first done.
    all: rewrite /extended_size /data_offset /data_size; destruct p; simpl; lia.
  Qed.

  Lemma wp_data_location api align p h ext :
    fntbl_entry api (impl_PyObject_GetTypeData align) -∗
    fntbl_entry align impl__align_up -∗ instance_space p ext -∗ measured_base h (base_size ext) -∗
    WP call_pair api p h {{ r, ⌜within_object p (data_offset type_alignment ext) r⌝ ∗
      measured_base h (base_size ext) }}.
  Proof.
    iIntros "Hfn Halign #Hbound Hbase".
    iPoseProof (data_bounds with "Hbound") as "#Hdata".
    iApply (wp_type_pair_named "obj" "cls" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_left_operand.
    iApply (wp_base_measure _ _ _ _ _ Hb with "Halign Hb Hbase").
    iIntros (v Hv) "Hb Hbase". iApply wp_right_operand.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_ptr_offset _ _ p _ _ (data_offset type_alignment ext));
      [apply val_to_of_loc|done|by rewrite offset_loc_sz1|].
    iNext. rewrite offset_loc_sz1; last done. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iFrame "Ha Hb Hbase". iDestruct (loc_in_bounds_ptr_in_range with "Hdata") as %[Hnz _].
    change (1 ≤ (p +ₗ data_offset type_alignment ext).2) in Hnz.
    iPureIntro. split; first apply val_to_of_loc. lia.
  Qed.
End Fields.
