From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Stack Ssize BufferLayout BufferAccess TypeSpec.
From SnakeEyes.CPython Require Import BufferCode BufferStorage BufferFlags BufferFillSpace BufferFillFrame.

Local Open Scope string_scope.

Section Arrays.
  Context `{!refinedcG Σ}.

  Definition stride_column p request :=
    inline_array (p +ₗ 56) (p +ₗ 24) 1 (if need_strides request then Some [1%Z] else None).

  Definition shape_column p n request :=
    inline_array (p +ₗ 48) (p +ₗ 16) n (if need_shape request then Some [n] else None).

  Lemma wps_fill_strides env frame p flags request Φ :
    fill_layout frame -> int_value flags request ->
    loc_in_bounds p 80 -∗ fill_view frame ↦ val_of_loc p -∗ fill_flags frame ↦ flags -∗
    (p +ₗ 56) ↦|void*| -∗
    (fill_view frame ↦ val_of_loc p -∗ fill_flags frame ↦ flags -∗ stride_column p request -∗
       WPs Goto "#5" {{ fill_blocks env frame, Φ }}) -∗
    WPs Goto "#4" {{ fill_blocks env frame, Φ }}.
  Proof.
    iIntros ((Ha & _ & _ & _ & _ & Hf) Hv) "#Hp Ha Hf Hcell Hnext". fill_jump.
    iApply (wps_write_pointer _ _ _ _ "strides" (p +ₗ 56) _ NULL_loc _ Ha
      with "Hp Ha Hcell"); [by eexists|done|apply val_to_of_loc|].
    iIntros "Ha Hcell". wps_bind. iApply (read_strides_flag _ _ _ Hf Hv with "Hf").
    iIntros (u Hu) "Hf". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    rewrite /stride_column. destruct (need_strides request); fill_jump.
    - iApply (wps_write_inline _ _ _ p "strides" "itemsize" (p +ₗ 56) (p +ₗ 24) 1 _ Ha
        with "Hp Ha Hcell"); [by eexists|by eexists|done|done|].
      iIntros "Ha Hcell". by iApply ("Hnext" with "Ha Hf Hcell").
    - iApply ("Hnext" with "Ha Hf"). by iLeft.
  Qed.

  Lemma wps_fill_shape env frame p n flags request Φ :
    fill_layout frame -> int_value flags request ->
    loc_in_bounds p 80 -∗ fill_view frame ↦ val_of_loc p -∗ fill_flags frame ↦ flags -∗
    (p +ₗ 36) ↦|it_layout i32| -∗ (p +ₗ 48) ↦|void*| -∗
    (fill_view frame ↦ val_of_loc p -∗ fill_flags frame ↦ flags -∗
       integer_field (p +ₗ 36) i32 1 -∗ shape_column p n request -∗
       WPs Goto "#4" {{ fill_blocks env frame, Φ }}) -∗
    WPs Goto "#3" {{ fill_blocks env frame, Φ }}.
  Proof.
    iIntros ((Ha & _ & _ & _ & _ & Hf) Hv) "#Hp Ha Hf Hdim Hcell Hnext". fill_jump.
    iApply (wps_write_int _ _ _ _ "ndim" (p +ₗ 36) _ 1 _ Ha
      with "Hp Ha Hdim"); [by eexists|done|done|]. iIntros "Ha Hdim".
    iApply (wps_write_pointer _ _ _ _ "shape" (p +ₗ 48) _ NULL_loc _ Ha
      with "Hp Ha Hcell"); [by eexists|done|apply val_to_of_loc|].
    iIntros "Ha Hcell". wps_bind.
    iApply (read_request_bit _ _ _ 3 Hf Hv ltac:(done) ltac:(done) with "Hf").
    iIntros (u Hu) "Hf". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    rewrite /shape_column /need_shape. destruct (Z.testbit request 3); fill_jump.
    - iApply (wps_write_inline _ _ _ p "shape" "len" (p +ₗ 48) (p +ₗ 16) n _ Ha
        with "Hp Ha Hcell"); [by eexists|by eexists|done|done|].
      iIntros "Ha Hcell". by iApply ("Hnext" with "Ha Hf Hdim Hcell").
    - iApply ("Hnext" with "Ha Hf Hdim"). by iLeft.
  Qed.

  Lemma wps_fill_end env frame p Φ :
    fill_layout frame ->
    loc_in_bounds p 80 -∗ fill_view frame ↦ val_of_loc p -∗
    (p +ₗ 64) ↦|void*| -∗ (p +ₗ 72) ↦|void*| -∗
    (fill_view frame ↦ val_of_loc p -∗ pointer_cell (p +ₗ 64) NULL_loc -∗
       pointer_cell (p +ₗ 72) NULL_loc -∗ Φ (i2v 0 i32)) -∗
    WPs Goto "#5" {{ fill_blocks env frame, Φ }}.
  Proof.
    iIntros ((Ha & _)) "#Hp Ha Hsub Hint Hnext". fill_jump.
    iApply (wps_write_pointer _ _ _ _ "suboffsets" (p +ₗ 64) _ NULL_loc _ Ha
      with "Hp Ha Hsub"); [by eexists|done|apply val_to_of_loc|]. iIntros "Ha Hsub".
    iApply (wps_write_pointer _ _ _ _ "internal" (p +ₗ 72) _ NULL_loc _ Ha
      with "Hp Ha Hint"); [by eexists|done|apply val_to_of_loc|]. iIntros "Ha Hint".
    iApply wps_return. by iApply ("Hnext" with "Ha Hsub Hint").
  Qed.
End Arrays.
