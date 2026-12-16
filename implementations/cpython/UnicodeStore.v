From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeUnit IntegerCell.

Local Open Scope Z_scope.

Section Store.
  Context `{!refinedcG Σ}.

  (* Both the constructor and PyUnicode_WRITE address one code unit
     using the signed index and the kind-dependent element layout. *)
  Lemma wps_store_unit_value width d j base iv i v c s Q Φ :
    has_layout_loc d void* -> has_layout_loc j (it_layout i64) ->
    val_to_Z iv i64 = Some i -> val_to_Z v (unit_type width) = Some c ->
    d ↦ val_of_loc base -∗ j ↦ iv -∗
    unit_address base width i ↦|it_layout (unit_type width)| -∗
    (d ↦ val_of_loc base -∗ j ↦ iv -∗
      ⌜has_layout_loc (unit_address base width i) (it_layout (unit_type width))⌝ -∗
      unit_address base width i ↦ v -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val d)))
          at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
            (use{IntOp i64} (Val j)) <-{IntOp (unit_type width)} Val v;
         s) {{ Q, Φ }}.
  Proof.
    iIntros (Hd Hj Hi Hv) "Hd Hj Hcell Hnext".
    iAssert (loc_in_bounds (unit_address base width i) 0) as "#Hbound".
    { iDestruct "Hcell" as (old) "(_ & _ & Hold)". by iApply (heap_mapsto_loc_in_bounds_0 with "Hold"). }
    wps_bind. wp_bind. iApply (wp_int_local _ _ _ _ _ Hj Hi with "Hj"). iIntros "Hj".
    wp_bind. iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_ptr_offset _ _ base _ _ i with "Hbound"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp (unit_type width)) with "Hcell");
      first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hloc) "Hcell". by iApply ("Hnext" with "Hd Hj [//] Hcell").
  Qed.

  Lemma wps_store_unit width d j base iv i v c s Q Φ :
    has_layout_loc d void* -> has_layout_loc j (it_layout i64) ->
    val_to_Z iv i64 = Some i -> val_to_Z v (unit_type width) = Some c ->
    d ↦ val_of_loc base -∗ j ↦ iv -∗
    unit_address base width i ↦|it_layout (unit_type width)| -∗
    (d ↦ val_of_loc base -∗ j ↦ iv -∗
      integer_field (unit_address base width i) (unit_type width) c -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val d)))
          at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
            (use{IntOp i64} (Val j)) <-{IntOp (unit_type width)} Val v;
         s) {{ Q, Φ }}.
  Proof.
    iIntros (Hd Hj Hi Hv) "Hd Hj Hcell Hnext".
    iApply (wps_store_unit_value _ _ _ _ _ _ _ _ _ _ _ Hd Hj Hi Hv with "Hd Hj Hcell").
    iIntros "Hd Hj %Hloc Hcell". iApply ("Hnext" with "Hd Hj").
    iSplit; first done. iExists v. by iFrame.
  Qed.
End Store.
