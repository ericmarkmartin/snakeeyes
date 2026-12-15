From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Unary Stack Branch Ssize BufferLayout.
From SnakeEyes.CPython Require Import Probe TruthOps GeometryCode BufferColumns BufferFields
  ContiguousFrame ContiguousLoop EffectiveAxes.

Local Open Scope string_scope.

Section Contiguity.
  Context `{!refinedcG Σ}.

  Lemma wps_contiguous_strides up frame p base g Φ :
    contiguous_layout frame -> valid_geometry g -> byte_count g <> 0 ->
    contiguous_empty frame p -∗ geometry_fields p base g -∗
    flag_exit (geometry_fields p base g) (in_order (contiguous_order up) g) Φ -∗
    WPs Goto "#1" {{ contiguous_blocks up frame, contiguous_post frame Φ }}.
  Proof.
    iIntros (Hl Hg Hnz) "(Ha & Hk & Hs & Hd) Hview HΦ". pose proof Hl as (Ha & _).
    iDestruct (view_bounds with "Hview") as "#Hp".
    iDestruct (view_columns p base g Hg) as "(_ & #Hsteps & _)".
    iPoseProof (read_column_test false _ _ _ "strides" _ _ _ ltac:(by eexists) Ha
      with "Hp Hsteps") as "#Htest".
    destruct up; contiguous_jump; wps_bind;
      iApply ("Htest" with "[$Ha $Hview]"); iIntros (v Hv) "[Ha Hview]";
      iApply (wps_if _ _ _ _ _ _ _ _ Hv); destruct (strides g) as [steps|] eqn:Hsteps'.
    - contiguous_jump. by iApply (wps_contiguous_explicit true _ _ _ _ _ _ Hl Hg Hsteps' Hnz
        with "[$Ha $Hk $Hs $Hd] Hview HΦ").
    - rewrite /in_order (proj2 (Z.eqb_neq _ _) Hnz) Hsteps'.
      by iApply (wps_effective_axes _ _ _ _ _ Hl Hg with "[$Ha $Hk $Hs $Hd] Hview HΦ").
    - contiguous_jump. by iApply (wps_contiguous_explicit false _ _ _ _ _ _ Hl Hg Hsteps' Hnz
        with "[$Ha $Hk $Hs $Hd] Hview HΦ").
    - contiguous_jump. rewrite /in_order (proj2 (Z.eqb_neq _ _) Hnz) Hsteps'.
      by iApply (return_contiguous _ _ _ _ true _ Hl with "[$Ha $Hk $Hs $Hd] Hview HΦ").
  Qed.

  Lemma read_contiguous_order up api a p base g :
    has_layout_loc a void* -> valid_geometry g ->
    fntbl_entry api (contiguous_body up) -∗
    reads_flag (a ↦ val_of_loc p ∗ geometry_fields p base g)
      (Call (Val api) [@{expr} use{PtrOp} (Val a)])%E (in_order (contiguous_order up) g).
  Proof.
    iIntros (Ha Hg) "#Hapi !>". iIntros (Φ) "[Ha Hview] HΦ".
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_contiguous_frame _ _ _ _ with "Hapi"). iIntros (frame Hl) "Hstate".
    iAssert (flag_exit (geometry_fields p base g) (in_order (contiguous_order up) g) Φ)
      with "[Ha HΦ]" as "Hdone".
    { iIntros (v Hv) "Hview". by iApply ("HΦ" with "[] [$Ha $Hview]"). }
    pose proof Hl as (Hview & _). iDestruct "Hstate" as "(Ha & Hk & Hs & Hd)".
    iPoseProof (read_view_length _ p base g Hview) as "#Hread".
    destruct up; contiguous_jump; wps_bind; iApply wp_left_operand;
      iApply ("Hread" with "[$Ha $Hview]"); iIntros (v Hv) "[Ha Hview]"; wp_bind;
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); try done.
    all: iNext; iApply (wp_int_eq _ _ _ (byte_count g) 0); try done.
    all: iNext; iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _));
      destruct (bool_decide (byte_count g = 0)) eqn:Hz; contiguous_jump.
    - apply bool_decide_eq_true in Hz. rewrite /in_order Hz. by iApply (return_contiguous _ _ _ _ true _ Hl
        with "[$Ha $Hk $Hs $Hd] Hview Hdone").
    - apply bool_decide_eq_false in Hz. by iApply (wps_contiguous_strides true _ _ _ _ _ Hl Hg Hz
        with "[$Ha $Hk $Hs $Hd] Hview Hdone").
    - apply bool_decide_eq_true in Hz. rewrite /in_order Hz. by iApply (return_contiguous _ _ _ _ true _ Hl
        with "[$Ha $Hk $Hs $Hd] Hview Hdone").
    - apply bool_decide_eq_false in Hz. by iApply (wps_contiguous_strides false _ _ _ _ _ Hl Hg Hz
        with "[$Ha $Hk $Hs $Hd] Hview Hdone").
  Qed.
End Contiguity.
