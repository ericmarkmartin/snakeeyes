From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack BufferLayout.
From SnakeEyes.CPython Require Import Probe TruthOps SequenceCheck GeometryCode
  BufferVectors BufferAxis BufferColumns BufferFields ContiguousFrame.

Local Open Scope string_scope.

Definition step_matches n step width := Z.leb n 1 || Z.eqb step width.
Definition large_axis e := BinOp (GtOp i32) (IntOp i64) (IntOp i64) e
  (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)).
Definition stride_mismatch frame :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (large_axis (use{IntOp i64} (Val (contiguous_dim frame)))%E)
    (BinOp (NeOp i32) (IntOp i64) (IntOp i64)
      (view_axis (contiguous_arg frame) "strides" (contiguous_index frame))
      (use{IntOp i64} (Val (contiguous_width frame)))%E).

Lemma step_mismatch n step width :
  negb (step_matches n step width) =
    (bool_decide (n > 1) && bool_decide (step <> width))%bool.
Proof.
  rewrite /step_matches negb_orb. f_equal.
  - destruct (Z.leb n 1) eqn:Hn; case_bool_decide; try done;
      [apply Z.leb_le in Hn|apply Z.leb_gt in Hn]; lia.
  - destruct (Z.eqb step width) eqn:Hs; case_bool_decide; try done;
      [apply Z.eqb_eq in Hs|apply Z.eqb_neq in Hs]; congruence.
Qed.

Section Steps.
  Context `{!refinedcG Σ}.

  Definition axis_state frame p kv sv dv : iProp Σ :=
    (contiguous_arg frame ↦ val_of_loc p ∗ contiguous_index frame ↦ kv ∗
      contiguous_width frame ↦ sv ∗ contiguous_dim frame ↦ dv)%I.

  Lemma read_mismatch frame p kv sv dv i width n stride step steps R :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some width ->
    val_to_Z dv i64 = Some n -> loc_in_bounds p 80 -∗
    column_loan R (p +ₗ 56) i stride (Some (step :: steps)) -∗
    reads_flag (axis_state frame p kv sv dv ∗ R) (stride_mismatch frame)
      (negb (step_matches n step width)).
  Proof.
    iIntros ((Ha & Hk & Hs & Hd) Hkv Hsv Hdv) "#Hp #Hloan".
    rewrite /stride_mismatch step_mismatch. iApply flag_and.
    - iIntros "!>" (Φ) "[(Ha & Hk & Hs & Hd) HR] HΦ". iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hd Hdv with "Hd"). iIntros "Hd". wp_bind.
      iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      iApply (wp_order _ _ _ n 1 true); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Ha $Hk $Hs $Hd $HR]"). by rewrite i2v_bool_Some.
    - iIntros "!> _ !>" (Φ) "[(Ha & Hk & Hs & Hd) HR] HΦ". iApply wp_left_operand.
      iApply (wp_view_axis _ _ _ "strides" _ _ _ _ _ _ _ ltac:(by eexists) Ha Hk Hkv
        with "Hp Hloan Ha Hk HR"). iIntros (v Hv) "Ha Hk HR". wp_bind.
      iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
      iApply (wp_int_ne _ _ _ step width); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Ha $Hk $Hs $Hd $HR]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wps_contiguous_test up frame p kv sv i base g left Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i ->
    i = axis_position up (Z.of_nat (dimensions g)) left ->
    contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
    (contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
      WPs Goto (if bool_decide (left <> 0%nat) then "#4" else "#5")
        {{ contiguous_blocks up frame, Φ }}) -∗
    WPs Goto "#3" {{ contiguous_blocks up frame, Φ }}.
  Proof.
    iIntros ((Ha & Hk & _) Hkv Hpos) "(Ha & Hk & Hs & Hd) Hview Hnext".
    iPoseProof (read_view_ndim _ p base g Ha) as "#Hdim".
    iPoseProof (read_axis_guard _ _ _ _ _ _ _ _ Hk Hkv Hpos with "Hdim") as "#Hguard".
    destruct up; contiguous_jump; wps_bind;
      iApply ("Hguard" with "[$Hk $Ha $Hview]"); iIntros (u Hu) "[Hk [Ha Hview]]";
      iApply (wps_if _ _ _ _ _ _ _ _ Hu); destruct (bool_decide (left <> 0%nat));
      by iApply ("Hnext" with "[$Ha $Hk $Hs $Hd] Hview").
  Qed.

  Lemma wps_contiguous_check up frame p kv sv i width n ns step steps R Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some width ->
    loc_in_bounds p 80 -∗
    column_loan R (p +ₗ 48) i (axis_delta up) (Some (n :: ns)) -∗
    column_loan R (p +ₗ 56) i (axis_delta up) (Some (step :: steps)) -∗
    contiguous_run frame p kv sv -∗ R -∗
    (∀ dv, ⌜val_to_Z dv i64 = Some n⌝ -∗ axis_state frame p kv sv dv -∗ R -∗
      WPs Goto (if step_matches n step width then "#8" else "#7")
        {{ contiguous_blocks up frame, Φ }}) -∗
    WPs Goto "#4" {{ contiguous_blocks up frame, Φ }}.
  Proof.
    iIntros (Hl Hkv Hsv) "#Hp #Hshape #Hstrides (Ha & Hk & Hs & Hd) HR Hnext".
    pose proof Hl as (Ha & Hk & _).
    common_jump. wps_bind.
    iApply (wp_view_axis _ _ _ "shape" _ _ _ _ _ _ _ ltac:(by eexists) Ha Hk Hkv
      with "Hp Hshape Ha Hk HR"). iIntros (dv Hdv) "Ha Hk HR".
    iApply (wps_store _ _ _ (IntOp i64) with "Hd"); first exact (val_to_Z_length _ _ _ Hdv).
    iIntros (_) "Hd". wps_bind.
    iPoseProof (read_mismatch _ _ _ _ _ _ _ _ _ _ _ _ Hl Hkv Hsv Hdv with "Hp Hstrides") as "#Htest".
    iApply ("Htest" with "[$Ha $Hk $Hs $Hd $HR]"). iIntros (v Hv) "[Hstate HR]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (step_matches n step width); by iApply ("Hnext" with "[] Hstate HR").
  Qed.

  Lemma wps_checked_width frame p kv sv dv width n Q Φ s :
    contiguous_layout frame -> val_to_Z sv i64 = Some width -> val_to_Z dv i64 = Some n ->
    (width * n)%Z ∈ i64 -> axis_state frame p kv sv dv -∗
    (∀ v, ⌜val_to_Z v i64 = Some (width * n)%Z⌝ -∗
       contiguous_run frame p kv v -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val (contiguous_width frame) <-{IntOp i64}
      ((use{IntOp i64} (Val (contiguous_width frame))) ×{IntOp i64, IntOp i64}
       (use{IntOp i64} (Val (contiguous_dim frame)))); s) {{ Q, Φ }}.
  Proof.
    iIntros ((_ & _ & Hs & Hd) Hsv Hdv Hmul) "(Ha & Hk & Hs & Hd) Hnext".
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs". wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hd Hdv with "Hd"). iIntros "Hd".
    iApply (wp_int_arithop _ _ _ _ width n (width * n)); [done|done|done|done|].
    iIntros (v Hv). iNext. have Hv' := val_to_of_Z _ _ _ _ Hv.
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
    iPoseProof (forget_int _ _ _ _ Hd Hdv with "Hd") as "Hd".
    iApply (wps_store _ _ _ (IntOp i64) with "Hs"); first exact (val_to_Z_length _ _ _ Hv').
    iIntros (_) "Hs". by iApply ("Hnext" with "[] [$Ha $Hk $Hs $Hd]").
  Qed.

  Lemma wps_contiguous_advance up frame p kv sv dv i width n nd left Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some width ->
    val_to_Z dv i64 = Some n -> (width * n)%Z ∈ i64 -> nd ∈ i32 ->
    i = axis_position up nd (S left) ->
    axis_state frame p kv sv dv -∗
    (∀ k s, ⌜val_to_Z k i32 = Some (i + axis_delta up)%Z⌝ -∗ ⌜val_to_Z s i64 = Some (width * n)%Z⌝ -∗
      contiguous_run frame p k s -∗ WPs Goto "#3" {{ contiguous_blocks up frame, Φ }}) -∗
    WPs Goto "#8" {{ contiguous_blocks up frame, Φ }}.
  Proof.
    iIntros (Hl Hkv Hsv Hdv Hmul Hnd Hpos) "Hstate Hnext". pose proof Hl as (_ & Hk & _).
    common_jump. destruct up; contiguous_jump;
      iApply (wps_checked_width _ _ _ _ _ _ _ _ _ _ Hl Hsv Hdv Hmul with "Hstate");
      iIntros (s Hs') "(Ha & Hk & Hs & Hd)"; contiguous_jump;
      iApply (wps_axis_advance _ _ _ _ _ _ _ _ _ Hk Hkv Hnd Hpos with "Hk");
      iIntros (k Hk') "Hk"; by iApply ("Hnext" with "[] [] [$Ha $Hk $Hs $Hd]").
  Qed.
End Steps.
