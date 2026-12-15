From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import Fields BufferVectors BufferAxis GeometryCode.

Local Open Scope string_scope.

Record stride_frame := StrideFrame {
  stride_count : loc;
  stride_shape : loc;
  stride_output : loc;
  stride_size : loc;
  stride_order : loc;
  stride_width : loc;
  stride_index : loc;
}.

Definition stride_layout frame :=
  has_layout_loc (stride_count frame) (it_layout i32) /\
  has_layout_loc (stride_shape frame) void* /\ has_layout_loc (stride_output frame) void* /\
  has_layout_loc (stride_width frame) (it_layout i64) /\
  has_layout_loc (stride_index frame) (it_layout i32).

Definition stride_blocks frame :=
  subst_stmt [("nd", val_of_loc (stride_count frame)); ("shape", val_of_loc (stride_shape frame));
    ("strides", val_of_loc (stride_output frame)); ("itemsize", val_of_loc (stride_size frame));
    ("fort", val_of_loc (stride_order frame)); ("sd", val_of_loc (stride_width frame));
    ("k", val_of_loc (stride_index frame))] <$> f_code impl_PyBuffer_FillContiguousStrides.

Definition stride_test (up : bool) := if up then "#3" else "#7".
Definition stride_continue (up : bool) := if up then "__cerb_continue0" else "__cerb_continue1".

Ltac stride_jump :=
  iApply wps_goto;
    [rewrite /stride_blocks lookup_fmap /impl_PyBuffer_FillContiguousStrides;
     cbn [f_code]; repeat (rewrite lookup_insert_ne; last by discriminate);
     rewrite lookup_insert; done
    |iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Definition stride_step frame s :=
  ((axis_offset (!{PtrOp} (Val (stride_output frame))) (stride_index frame)) <-{IntOp i64}
     (use{IntOp i64} (Val (stride_width frame)));
   (Val (stride_width frame)) <-{IntOp i64}
     ((use{IntOp i64} (Val (stride_width frame))) ×{IntOp i64, IntOp i64}
       (use{IntOp i64} (axis_offset (!{PtrOp} (Val (stride_shape frame))) (stride_index frame))));
   s)%E.

Section Loop.
  Context `{!refinedcG Σ}.

  Definition stride_state frame p r nd kv sv : iProp Σ :=
    (stride_count frame ↦ nd ∗ stride_shape frame ↦ val_of_loc p ∗
      stride_output frame ↦ val_of_loc r ∗ stride_index frame ↦ kv ∗ stride_width frame ↦ sv)%I.

  Lemma wps_stride_step frame p r nd kv sv i width q n s Φ :
    stride_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some width ->
    (width * n)%Z ∈ i64 ->
    stride_state frame p r nd kv sv -∗
    axis_number q (axis_address p i) n -∗ axis_space (axis_address r i) n -∗
    (∀ v, ⌜val_to_Z v i64 = Some (width * n)%Z⌝ -∗
      stride_state frame p r nd kv v -∗ axis_number q (axis_address p i) n -∗
      axis_number 1 (axis_address r i) width -∗ WPs s {{ stride_blocks frame, Φ }}) -∗
    WPs stride_step frame s {{ stride_blocks frame, Φ }}.
  Proof.
    iIntros ((Hnd & Hp & Hr & Hs & Hk) Hkv Hsv Hmul)
      "(Hnd & Hp & Hr & Hk & Hs) Hn [#Hbounds Hslot] Hnext".
    iPoseProof (read_local _ r Hr) as "#Hout".
    iPoseProof (read_local _ p Hp) as "#Hshape".
    rewrite /stride_step. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs". wps_bind.
    iApply (wp_axis_address _ _ _ _ _ _ _ Hk Hkv with "Hout Hbounds Hk Hr").
    iIntros "Hk Hr". iApply (wps_store _ _ _ (IntOp i64) with "Hslot");
      first exact (val_to_Z_length _ _ _ Hsv).
    iIntros (Hslot) "Hslot". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
    iApply wp_right_operand.
    iApply (wp_axis_read _ _ _ _ _ _ _ _ _ Hk Hkv with "Hshape Hk Hp Hn").
    iIntros (u Hu) "Hk Hp Hn".
    iApply (wp_int_arithop _ _ _ _ width n (width * n)); [done|done|done|done|].
    iIntros (v Hv). iNext. have Hv' := val_to_of_Z _ _ _ _ Hv.
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
    iApply (wps_store _ _ _ (IntOp i64) with "Hs"); first exact (val_to_Z_length _ _ _ Hv').
    iIntros (_) "Hs". iApply ("Hnext" with "[] [$Hnd $Hp $Hr $Hk $Hs] Hn [$Hbounds Hslot]"); first done.
    iExists sv. by iFrame.
  Qed.

  Lemma wps_stride_test up frame p r nd kv sv n i left Φ :
    stride_layout frame -> val_to_Z nd i32 = Some n -> val_to_Z kv i32 = Some i ->
    i = axis_position up n left ->
    stride_state frame p r nd kv sv -∗
    (stride_state frame p r nd kv sv -∗
      WPs (if bool_decide (left <> 0%nat)
            then stride_step frame (Goto (stride_continue up)) else Goto "#1")
        {{ stride_blocks frame, Φ }}) -∗
    WPs Goto (stride_test up) {{ stride_blocks frame, Φ }}.
  Proof.
    iIntros ((Hnd & _ & _ & _ & Hk) Hnv Hkv Hpos) "(Hnd & Hp & Hr & Hk & Hs) Hnext".
    iPoseProof (read_dim_local _ _ _ Hnd Hnv) as "#Hdim".
    iPoseProof (read_axis_guard _ _ _ _ _ _ _ _ Hk Hkv Hpos with "Hdim") as "#Hguard".
    destruct up; stride_jump; wps_bind;
      iApply ("Hguard" with "[$Hk $Hnd]"); iIntros (v Hv) "[Hk Hnd]";
      iApply (wps_if _ _ _ _ _ _ _ _ Hv); destruct (bool_decide (left <> 0%nat));
      stride_jump; by iApply ("Hnext" with "[$Hnd $Hp $Hr $Hk $Hs]").
  Qed.

  Lemma wps_stride_advance up frame kv i n left Φ :
    stride_layout frame -> val_to_Z kv i32 = Some i -> n ∈ i32 ->
    i = axis_position up n (S left) ->
    stride_index frame ↦ kv -∗
    (∀ v, ⌜val_to_Z v i32 = Some (i + axis_delta up)%Z⌝ -∗ stride_index frame ↦ v -∗
      WPs Goto (stride_test up) {{ stride_blocks frame, Φ }}) -∗
    WPs Goto (stride_continue up) {{ stride_blocks frame, Φ }}.
  Proof.
    iIntros ((_ & _ & _ & _ & Hk) Hkv Hn Hpos) "Hk Hnext".
    destruct up; stride_jump; by iApply (wps_axis_advance _ _ _ _ _ _ _ _ _ Hk Hkv Hn Hpos
      with "Hk Hnext").
  Qed.

  Definition stride_stack frame : iProp Σ :=
    (stride_count frame ↦|it_layout i32| ∗ stride_shape frame ↦|void*| ∗
     stride_output frame ↦|void*| ∗ stride_index frame ↦|it_layout i32| ∗
     stride_width frame ↦|it_layout i64|)%I.

  Lemma close_stride frame p r nd kv sv n i width :
    stride_layout frame -> val_to_Z nd i32 = Some n -> val_to_Z kv i32 = Some i ->
    val_to_Z sv i64 = Some width -> stride_state frame p r nd kv sv -∗ stride_stack frame.
  Proof.
    iIntros ((Hnd & Hp & Hr & Hs & Hk) Hnv Hkv Hsv) "(Hnd & Hp & Hr & Hk & Hs)".
    iPoseProof (forget_int _ _ _ _ Hnd Hnv with "Hnd") as "Hnd".
    iPoseProof (forget_int _ _ _ _ Hk Hkv with "Hk") as "Hk".
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr". by iFrame.
  Qed.

  (* Both orders execute the same store and multiplication. The
     induction follows the remaining axes in execution order. *)
  Lemma wps_stride_loop up frame p r nd n q xs kv sv i width (Φ : val -> iProp Σ) :
    stride_layout frame -> val_to_Z nd i32 = Some n -> val_to_Z kv i32 = Some i ->
    val_to_Z sv i64 = Some width -> i = axis_position up n (length xs) ->
    safe_products (max_int ssize_t) width xs ->
    stride_state frame p r nd kv sv -∗
    axis_vector (axis_number q) p i (axis_delta up) xs -∗
    axis_vector axis_space r i (axis_delta up) xs -∗
    (stride_stack frame -∗ axis_vector (axis_number q) p i (axis_delta up) xs -∗
     axis_vector (axis_number 1) r i (axis_delta up) (forward width xs) -∗ Φ VOID) -∗
    WPs Goto (stride_test up) {{ stride_blocks frame, Φ }}.
  Proof.
    revert kv sv i width. induction xs as [|x xs IH].
    all: intros kv sv i width Hl Hnd Hkv Hsv Hpos Hsafe;
      iIntros "Hstate Hshape Hwrite Hdone";
      iApply (wps_stride_test _ _ _ _ _ _ _ _ _ _ _ Hl Hnd Hkv Hpos with "Hstate").
    - iIntros "Hstate". stride_jump. iApply wps_return.
      iPoseProof (close_stride _ _ _ _ _ _ _ _ _ Hl Hnd Hkv Hsv with "Hstate") as "Hstack".
      by iApply ("Hdone" with "Hstack Hshape Hwrite").
    - destruct Hsafe as [_ [_ Hsafe]].
      have Hmul : (width * x)%Z ∈ i64.
      { have [Hlo Hhi] : (0 <= width * x <= max_int ssize_t)%Z by destruct xs; exact (proj1 Hsafe).
        split; last done.
        exact (Z.le_trans (min_int i64) 0 _ ltac:(done) Hlo). }
      iIntros "Hstate". iDestruct "Hshape" as "[Hx Hshape]". iDestruct "Hwrite" as "[Hy Hwrite]".
      iApply (wps_stride_step _ _ _ _ _ _ _ _ _ _ _ _ Hl Hkv Hsv Hmul with "Hstate Hx Hy").
      iIntros (u Hu) "(Hnd & Hp & Hr & Hk & Hs) Hx Hy".
      iApply (wps_stride_advance _ _ _ _ _ _ _ Hl Hkv (val_to_Z_in_range _ _ _ Hnd) Hpos with "Hk").
      iIntros (v Hv) "Hk".
      iApply (IH v u (i + axis_delta up)%Z (width * x)%Z Hl Hnd Hv Hu
        (axis_position_next _ _ _ _ Hpos) Hsafe with "[$Hnd $Hp $Hr $Hk $Hs] Hshape Hwrite").
      iIntros "Hstack Hshape Hwritten".
      by iApply ("Hdone" with "Hstack [$Hx $Hshape] [$Hy $Hwritten]").
  Qed.
End Loop.
