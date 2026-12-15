From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch TypeInfo.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck TypeDataCode TypeAlignment TypeFields.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition available_size total base := Z.max 0 (total - padded type_alignment base).

Lemma extension_available ext :
  available_size (extended_size type_alignment ext) (base_size ext) = data_size type_alignment ext.
Proof.
  have Hsize := padded_bounds type_alignment (requested ext) ltac:(done).
  have Hpos := requested_valid ext.
  rewrite /available_size /extended_size /data_offset /data_size. lia.
Qed.

Lemma measured_difference total base :
  total ∈ i64 -> 0 ≤ total -> alignable base -> total - padded type_alignment base ∈ i64.
Proof.
  intros Htotal Hpos [Hb Hmax].
  have Hpad := padded_bounds type_alignment base ltac:(done).
  change (-2^63 ≤ total ≤ 2^63-1) in Htotal.
  change (base + 16 ≤ 2^63-1) in Hmax.
  change (-2^63 ≤ total - padded type_alignment base ≤ 2^63-1).
  rewrite /type_alignment in Hpad |- *. lia.
Qed.

Section Measure.
  Context `{!refinedcG Σ}.

  (* This also covers a type whose actual tp_basicsize lies below
     the rounded base. CPython clamps a negative difference to zero. *)
  Lemma wp_available_size api align h total base :
    0 ≤ total ->
    fntbl_entry api (impl_PyType_GetTypeDataSize align) -∗
    fntbl_entry align impl__align_up -∗ measured_size h total -∗ measured_base h base -∗
    WP call_ptr api h {{ r, ⌜val_to_Z r i64 = Some (available_size total base)⌝ ∗
      measured_size h total ∗ measured_base h base }}.
  Proof.
    iIntros (Hpos) "Hfn Halign Hsize Hbase".
    iAssert (⌜alignable base⌝)%I as %Hbase. { iDestruct "Hbase" as "[$ _]". }
    iApply (wp_one_local_layout (it_layout i64) "cls" "result" with "Hfn"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb".
    iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_left_operand. iPoseProof (read_local _ h Ha) as "#Hread".
    iApply (read_int_field _ _ _ struct__typeobject "tp_basicsize" i64 total _
      ltac:(by eexists) with "Hread Ha Hsize"). iIntros (v Hv) "Ha Hsize".
    iApply wp_right_operand.
    iApply (wp_base_measure _ _ _ _ _ Ha with "Halign Ha Hbase"). iIntros (u Hu) "Ha Hbase".
    set diff := total - padded type_alignment base.
    iApply (wp_int_arithop _ _ _ _ total (padded type_alignment base) diff);
      [done|done|done|exact (measured_difference _ _ (val_to_Z_in_range _ _ _ Hv) Hpos Hbase)|].
    iIntros (r Hr). iNext. have Hdiff := val_to_of_Z _ _ _ _ Hr.
    iApply (wps_store _ _ _ (IntOp i64) with "Hb"); first exact (val_to_Z_length _ _ _ Hdiff).
    iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hdiff with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_integer_cast _ _ 0); [done|done|]. iIntros (z Hz).
    iApply (wp_int_lt _ _ _ _ _ _ Hdiff Hz). iNext.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (diff < 0)))); first apply i2v_bool_Some.
    destruct (decide (diff < 0)) as [Hneg|Hnonneg].
    - rewrite (bool_decide_true (diff < 0)); last done.
      iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_integer_cast _ _ 0); [done|done|]. iIntros (out Hout).
      iApply wps_return. iPoseProof (forget_int _ _ _ _ Hb Hdiff with "Hb") as "Hb".
      rewrite /frame_post /available_size -/diff Z.max_l; last lia. by iFrame.
    - rewrite (bool_decide_false (diff < 0)); last done.
      iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=. iNext.
      iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=. iNext.
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hdiff with "Hb"). iIntros "Hb".
      iApply wps_return. iPoseProof (forget_int _ _ _ _ Hb Hdiff with "Hb") as "Hb".
      rewrite /frame_post /available_size -/diff Z.max_r; last lia. by iFrame.
  Qed.
End Measure.
