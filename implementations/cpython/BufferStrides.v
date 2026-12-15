From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack Ssize BufferLayout.
From SnakeEyes.CPython Require Import TruthOps BufferVectors BufferAxis BufferStrideLoop GeometryCode.

Local Open Scope string_scope.

Section Strides.
  Context `{!refinedcG Σ}.

  Lemma wps_stride_init frame up nd n Φ :
    has_layout_loc (stride_count frame) (it_layout i32) ->
    val_to_Z nd i32 = Some (Z.of_nat n) ->
    stride_count frame ↦ nd -∗ stride_index frame ↦|it_layout i32| -∗
    (∀ kv, ⌜val_to_Z kv i32 = Some (axis_position up (Z.of_nat n) n)⌝ -∗
      ⌜has_layout_loc (stride_index frame) (it_layout i32)⌝ -∗
      stride_index frame ↦ kv -∗ stride_count frame ↦ nd -∗
      WPs Goto (stride_test up) {{ stride_blocks frame, Φ }}) -∗
    WPs Goto (if up then "#2" else "#6") {{ stride_blocks frame, Φ }}.
  Proof.
    iIntros (Ha Hnd) "Ha Hk Hnext".
    iPoseProof (read_dim_local _ _ _ Ha Hnd) as "#Hread".
    destruct up; stride_jump.
    - by iApply (wps_axis_init _ _ _ true with "Hread Ha Hk Hnext").
    - by iApply (wps_axis_init _ _ _ false with "Hread Ha Hk Hnext").
  Qed.

  Definition stride_post frame q p r axes width order (_ : val) : iProp Σ :=
    (stride_stack frame ∗ stride_size frame ↦|it_layout i32| ∗ stride_order frame ↦|it_layout u8| ∗
     numbers q p axes ∗ numbers 1 r (SnakeEyes.Runtime.BufferLayout.fill order width axes))%I.

  Lemma wps_stride_body frame q p r nd size tag axes width order :
    has_layout_loc (stride_count frame) (it_layout i32) ->
    has_layout_loc (stride_shape frame) void* -> has_layout_loc (stride_output frame) void* ->
    has_layout_loc (stride_size frame) (it_layout i32) -> has_layout_loc (stride_order frame) (it_layout u8) ->
    int_value nd (Z.of_nat (length axes)) -> int_value size width -> order_value tag order ->
    fill_allowed (max_int ssize_t) order width axes ->
    stride_count frame ↦ nd -∗ stride_shape frame ↦ val_of_loc p -∗ stride_output frame ↦ val_of_loc r -∗
    stride_size frame ↦ size -∗ stride_order frame ↦ tag -∗
    stride_width frame ↦|it_layout i64| -∗ stride_index frame ↦|it_layout i32| -∗
    numbers q p axes -∗ number_space r (length axes) -∗
    WPs Goto "#0" {{ stride_blocks frame, stride_post frame q p r axes width order }}.
  Proof.
    iIntros (Ha Hp Hr Hsize Htag Hnd Hwidth [Horder Hrange] [_ Hsafe])
      "Ha Hp Hr Hsize Htag Hs Hk Hread Hwrite".
    stride_jump.
    wps_bind. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hsize Hwidth with "Hsize"). iIntros "Hsize".
    iApply (wp_integer_cast _ _ width); [done| |].
    { have Hfits := val_to_Z_in_range _ _ _ Hwidth.
      change (-(2^31) <= width <= 2^31 - 1) in Hfits. change (-(2^63) <= width <= 2^63 - 1). lia. }
    iIntros (sv Hsv). iApply (wps_store _ _ _ (IntOp i64) with "Hs"); first exact (val_to_Z_length _ _ _ Hsv).
    iIntros (Hs) "Hs". wps_bind. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Htag Horder with "Htag"). iIntros "Htag".
    iApply (wp_integer_cast _ _ order); [done| |].
    { change (-(2^31) <= order <= 2^31 - 1). lia. }
    iIntros (v Hv). iApply (wp_int_eq _ _ _ order f_order); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    have Heq : bool_decide (order = f_order) = Z.eqb order f_order.
    { case_bool_decide as H; symmetry; [by apply Z.eqb_eq|by apply Z.eqb_neq]. }
    rewrite Heq. iPoseProof (forget_int _ _ _ _ Hsize Hwidth with "Hsize") as "Hsize".
    iPoseProof (forget_int _ _ _ _ Htag Horder with "Htag") as "Htag".
    iDestruct (fill_vectors q p r order width axes with "Hread Hwrite") as "(Hread & Hwrite & Hclose)".
    iAssert (WPs Goto (if Z.eqb order f_order then "#2" else "#6")
      {{ stride_blocks frame, stride_post frame q p r axes width order }})%I
      with "[Ha Hp Hr Hsize Htag Hs Hk Hread Hwrite Hclose]" as "Hloop"; last by destruct (Z.eqb order f_order).
    iApply (wps_stride_init _ _ _ _ _ Ha Hnd with "Ha Hk").
    iIntros (kv Hkv Hk) "Hk Ha".
    have Hl : stride_layout frame by repeat split.
    rewrite -axis_position_start in Hkv.
    iApply (wps_stride_loop (Z.eqb order f_order) _ _ _ _ _ _ _ _ _ _ _ _ Hl Hnd Hkv Hsv
      with "[$Ha $Hp $Hr $Hk $Hs] Hread Hwrite"); [by rewrite fastest_length axis_position_start|done|].
    iIntros "Hstack Hread Hwrite". iFrame "Hstack Hsize Htag". by iApply ("Hclose" with "Hread Hwrite").
  Qed.

  Theorem wp_PyBuffer_FillContiguousStrides api :
    fntbl_entry api impl_PyBuffer_FillContiguousStrides -∗ strides_api api.
  Proof.
    iIntros "#Hapi". iIntros (q) "!>".
    iIntros (nd p r size tag axes width order (Hnd & Hsize & Htag & Hsafe)) "Hread Hwrite".
    iApply (wp_call (val_of_loc api) [nd; val_of_loc p; val_of_loc r; size; tag] with "Hapi").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hnd).
      do 2 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hsize).
      constructor; first exact (val_to_Z_length _ _ _ (proj1 Htag)). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst.
      inversion H3 as [|d ? l4 ? Hd H4]; subst.
      inversion H4 as [|e ? l5 ? He H5]; subst. inversion H5; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|s [|k [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & He & _)".
      iDestruct "Hlocals" as "(Hs & Hk & _)".
      set frame := StrideFrame a b c d e s k.
      iExists (stride_post frame q p r axes width order). iSplitL.
      + by iApply (wps_stride_body frame _ _ _ _ _ _ _ _ _ Ha Hb Hc Hd He Hnd Hsize Htag Hsafe
          with "Ha Hb Hc Hd He Hs Hk Hread Hwrite").
      + iIntros (v) "((Ha & Hb & Hc & Hk & Hs) & Hd & He & Hout)". by iFrame.
  Qed.
End Strides.
