From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack Ssize BufferLayout.
From SnakeEyes.CPython Require Import GeometryCode LongWord TruthOps BufferVectors BufferAxis
  BufferColumns BufferFields ContiguousFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Notation axes_of := SnakeEyes.Runtime.BufferLayout.option_list.

Lemma effective_head n xs :
  Z.of_nat (effective_axes (n :: xs)) =
  bool_to_Z (bool_decide (n > 1)) + Z.of_nat (effective_axes xs).
Proof.
  rewrite /effective_axes /=. destruct (1 <? n) eqn:Hn; case_bool_decide;
    [|apply Z.ltb_lt in Hn; lia|apply Z.ltb_ge in Hn; lia|done].
  change (bool_to_Z true) with 1. simpl length. lia.
Qed.

Lemma at_most_one m : Nat.leb m 1 = bool_decide (Z.of_nat m <= 1).
Proof.
  destruct (Nat.leb m 1) eqn:Hm; case_bool_decide; try done;
    [apply Nat.leb_le in Hm|apply Nat.leb_gt in Hm]; lia.
Qed.

Section Effective.
  Context `{!refinedcG Σ}.

  Lemma wps_effective_test frame p kv sv i base g left Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i ->
    i = axis_position true (Z.of_nat (dimensions g)) left ->
    contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
    (contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
      WPs Goto (if bool_decide (left <> 0%nat) then "#12" else "#13")
        {{ contiguous_blocks true frame, Φ }}) -∗
    WPs Goto "#11" {{ contiguous_blocks true frame, Φ }}.
  Proof.
    iIntros ((Ha & Hk & _) Hkv Hpos) "(Ha & Hk & Hs & Hd) Hview Hnext".
    iPoseProof (read_view_ndim _ p base g Ha) as "#Hdim".
    iPoseProof (read_axis_guard _ _ _ _ _ _ _ _ Hk Hkv Hpos with "Hdim") as "#Hguard".
    contiguous_jump. wps_bind. iApply ("Hguard" with "[$Hk $Ha $Hview]").
    iIntros (u Hu) "[Hk [Ha Hview]]". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    destruct (bool_decide (left <> 0%nat)); by iApply ("Hnext" with "[$Ha $Hk $Hs $Hd] Hview").
  Qed.

  Lemma wps_effective_finish frame p kv sv i count R Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some count ->
    contiguous_run frame p kv sv -∗ R -∗ flag_exit R (bool_decide (count <= 1)) Φ -∗
    WPs Goto "#13" {{ contiguous_blocks true frame, contiguous_post frame Φ }}.
  Proof.
    iIntros (Hl Hkv Hsv) "(Ha & Hk & Hs & Hd) HR HΦ".
    pose proof Hl as (_ & _ & Hs & _).
    contiguous_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs". wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_le _ _ _ count 1); [done|done|]. iNext.
    iPoseProof (finish_contiguous _ _ _ _ _ _ Hl Hkv Hsv with "[$Ha $Hk $Hs $Hd]") as "Hstack".
    by iApply (return_contiguous _ _ _ _ _ _ Hl with "Hstack HR HΦ").
  Qed.

  Lemma wps_effective_step frame p kv sv i count n xs R Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some count ->
    0 <= count <= i ->
    loc_in_bounds p 80 -∗ column_loan R (p +ₗ 48) i 1 (Some (n :: xs)) -∗
    contiguous_run frame p kv sv -∗ R -∗
    (∀ v, ⌜val_to_Z v i64 = Some (count + bool_to_Z (bool_decide (n > 1)))%Z⌝ -∗
      contiguous_run frame p kv v -∗ R -∗
      WPs Goto "#14" {{ contiguous_blocks true frame, Φ }}) -∗
    WPs Goto "#12" {{ contiguous_blocks true frame, Φ }}.
  Proof.
    iIntros ((Ha & Hk & Hs & _) Hkv Hsv Hbound) "#Hp #Hloan (Ha & Hk & Hs & Hd) HR Hnext".
    contiguous_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_view_axis _ _ _ "shape" _ _ _ _ _ _ _ ltac:(by eexists) Ha Hk Hkv
      with "Hp Hloan Ha Hk HR"). iIntros (u Hu) "Ha Hk HR". wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_order _ _ _ n 1 true); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (n > 1)).
    - have Hsafe : count + 1 ∈ i64.
      { have Hi := val_to_Z_in_range _ _ _ Hkv.
        change (-(2^31) <= i <= 2^31-1) in Hi. change (-(2^63) <= count + 1 <= 2^63 - 1). lia. }
      contiguous_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs". wp_bind.
      iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      iApply (wp_int_arithop _ _ _ _ count 1 (count + 1)); [done|done|done|done|].
      iIntros (v Hv). iNext. have Hv' := val_to_of_Z _ _ _ _ Hv.
      iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
      iApply (wps_store _ _ _ (IntOp i64) with "Hs"); first exact (val_to_Z_length _ _ _ Hv').
      iIntros (_) "Hs". by iApply ("Hnext" with "[] [$Ha $Hk $Hs $Hd] HR").
    - contiguous_jump. rewrite Z.add_0_r.
      by iApply ("Hnext" with "[] [$Ha $Hk $Hs $Hd] HR").
  Qed.

  Lemma wps_effective_loop frame p base g xs kv sv i count Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some count ->
    i = axis_position true (Z.of_nat (dimensions g)) (length xs) -> 0 <= count <= i ->
    column_loan (geometry_fields p base g) (p +ₗ 48) i 1 (Some xs) -∗
    contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
    flag_exit (geometry_fields p base g)
      (bool_decide (count + Z.of_nat (effective_axes xs) <= 1)) Φ -∗
    WPs Goto "#11" {{ contiguous_blocks true frame, contiguous_post frame Φ }}.
  Proof.
    revert kv sv i count. induction xs as [|n xs IH];
      intros kv sv i count Hl Hkv Hsv Hpos Hbound;
      iIntros "#Hshape Hstate Hview HΦ";
      iApply (wps_effective_test _ _ _ _ _ _ _ _ _ Hl Hkv Hpos with "Hstate Hview");
      iIntros "Hstate Hview".
    - change (Z.of_nat (effective_axes [])) with 0. rewrite Z.add_0_r.
      by iApply (wps_effective_finish _ _ _ _ _ _ _ _ Hl Hkv Hsv with "Hstate Hview HΦ").
    - iDestruct (view_bounds with "Hview") as "#Hp".
      iDestruct (dimensions_fit with "Hview") as %Hdim.
      iApply (wps_effective_step _ _ _ _ _ _ _ _ _ _ Hl Hkv Hsv Hbound
        with "Hp Hshape Hstate Hview").
      iIntros (s Hs) "(Ha & Hk & Hs & Hd) Hview".
      pose proof Hl as (_ & Hk & _). contiguous_jump. contiguous_jump.
      iApply (wps_axis_advance _ _ _ _ _ _ _ _ _ Hk Hkv Hdim Hpos with "Hk").
      iIntros (k Hk') "Hk". iPoseProof (column_tail with "Hshape") as "#Hxs".
      rewrite effective_head Z.add_assoc.
      have Hnext : 0 <= count + bool_to_Z (bool_decide (n > 1)) <= i + 1.
      { destruct (bool_decide (n > 1)); rewrite /bool_to_Z; lia. }
      iApply (IH k s _ _ Hl Hk' Hs (axis_position_next _ _ _ _ Hpos) Hnext
        with "Hxs [$Ha $Hk $Hs $Hd] Hview HΦ").
  Qed.

  (* When no strides are supplied, CPython's Fortran test counts the
     axes larger than one. The count is bounded by the loop index. *)
  Lemma wps_effective_axes frame p base g Φ :
    contiguous_layout frame -> valid_geometry g ->
    contiguous_empty frame p -∗ geometry_fields p base g -∗
    flag_exit (geometry_fields p base g)
      (Nat.leb (dimensions g) 1 || Nat.leb (effective_axes (axes_of (shape g))) 1)%bool Φ -∗
    WPs Goto "#9" {{ contiguous_blocks true frame, contiguous_post frame Φ }}.
  Proof.
    iIntros (Hl Hg) "(Ha & Hk & Hs & Hd) Hview HΦ". pose proof Hl as (Ha & _).
    contiguous_jump. wps_bind. iApply wp_left_operand.
    iApply (read_view_ndim _ _ _ _ Ha with "[$Ha $Hview]"). iIntros (v Hv) "[Ha Hview]".
    iApply (wp_int_le _ _ _ (Z.of_nat (dimensions g)) 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    rewrite -at_most_one. destruct (Nat.leb (dimensions g) 1) eqn:Hfew.
    - contiguous_jump.
      by iApply (return_contiguous _ _ _ _ true _ Hl with "[$Ha $Hk $Hs $Hd] Hview HΦ").
    - apply Nat.leb_gt in Hfew. destruct (many_axes g Hg Hfew) as (xs & Hshape & Hlen).
      iDestruct (view_columns p base g Hg) as "(#Hshape & _)".
      rewrite Hshape. contiguous_jump. contiguous_jump. wps_bind.
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wps_store _ _ _ (IntOp i64) with "Hs"); first done. iIntros (_) "Hs".
      iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first done. iIntros (_) "Hk".
      have Hpos : 0 = axis_position true (Z.of_nat (dimensions g)) (length xs).
      { by rewrite /axis_position Hlen Z.sub_diag. }
      rewrite at_most_one.
      iApply (wps_effective_loop frame p base g xs (i2v 0 i32) (i2v 0 i64) 0 0 Φ Hl
        ltac:(done) ltac:(done) Hpos ltac:(lia) with "Hshape [$Ha $Hk $Hs $Hd] Hview HΦ").
  Qed.
End Effective.
