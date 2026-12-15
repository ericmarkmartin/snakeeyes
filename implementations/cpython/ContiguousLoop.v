From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Stack Ssize BufferLayout.
From SnakeEyes.CPython Require Import GeometryCode BufferVectors BufferAxis BufferColumns
  BufferFields ContiguousFrame ContiguousStep.

Local Open Scope string_scope.
Local Notation axes_of := SnakeEyes.Runtime.BufferLayout.option_list.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_contiguous_loop up frame p base g xs steps kv sv i width Φ :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some width ->
    i = axis_position up (Z.of_nat (dimensions g)) (length xs) -> length steps = length xs ->
    safe_products (max_int i64) width xs ->
    column_loan (geometry_fields p base g) (p +ₗ 48) i (axis_delta up) (Some xs) -∗
    column_loan (geometry_fields p base g) (p +ₗ 56) i (axis_delta up) (Some steps) -∗
    contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
    flag_exit (geometry_fields p base g) (check_steps width xs steps) Φ -∗
    WPs Goto "#3" {{ contiguous_blocks up frame, contiguous_post frame Φ }}.
  Proof.
    revert steps kv sv i width. induction xs as [|n xs IH];
      intros [|step steps] kv sv i width Hl Hkv Hsv Hpos Hlen Hsafe; try discriminate.
    all: iIntros "#Hshape #Hsteps Hstate Hview HΦ";
      iApply (wps_contiguous_test _ _ _ _ _ _ _ _ _ _ Hl Hkv Hpos with "Hstate Hview");
      iIntros "Hstate Hview".
    - common_jump.
      iPoseProof (finish_contiguous _ _ _ _ _ _ Hl Hkv Hsv with "Hstate") as "Hstack".
      by iApply (return_contiguous _ _ _ _ true _ Hl with "Hstack Hview HΦ").
    - destruct Hsafe as [_ [_ Hsafe]].
      have Hmul : (width * n)%Z ∈ i64.
      { have [Hlo Hhi] : (0 <= width * n <= max_int i64)%Z by destruct xs; exact (proj1 Hsafe).
        split; last done. exact (Z.le_trans (min_int i64) 0 _ ltac:(done) Hlo). }
      iDestruct (view_bounds with "Hview") as "#Hp".
      iDestruct (dimensions_fit with "Hview") as %Hdim.
      iApply (wps_contiguous_check _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hkv Hsv
        with "Hp Hshape Hsteps Hstate Hview").
      iIntros (dv Hdv) "Hstate Hview".
      change (check_steps width (n :: xs) (step :: steps)) with
        (step_matches n step width && check_steps (width * n)%Z xs steps)%bool.
      destruct (step_matches n step width).
      + iApply (wps_contiguous_advance _ _ _ _ _ _ _ _ _ _ _ _ Hl Hkv Hsv Hdv Hmul Hdim Hpos
          with "Hstate").
        iIntros (k s Hk Hs) "Hstate".
        iPoseProof (column_tail with "Hshape") as "#Hxs".
        iPoseProof (column_tail with "Hsteps") as "#Hrest".
        iApply (IH steps k s (i + axis_delta up)%Z (width * n)%Z Hl Hk Hs
          (axis_position_next _ _ _ _ Hpos) (Nat.succ_inj _ _ Hlen) Hsafe
          with "Hxs Hrest Hstate Hview HΦ").
      + common_jump. iDestruct "Hstate" as "(Ha & Hk & Hs & Hd)".
        pose proof Hl as (_ & _ & _ & Hd).
        iPoseProof (forget_int _ _ _ _ Hd Hdv with "Hd") as "Hd".
        iPoseProof (finish_contiguous _ _ _ _ _ _ Hl Hkv Hsv with "[$Ha $Hk $Hs $Hd]") as "Hstack".
        by iApply (return_contiguous _ _ _ _ false _ Hl with "Hstack Hview HΦ").
  Qed.

  Lemma length_fits p base g :
    geometry_fields p base g -∗ ⌜byte_count g ∈ i64⌝.
  Proof.
    iIntros "(_ & _ & Hn & _)". iDestruct "Hn" as (v [_ Hv]) "_".
    iPureIntro. exact (val_to_Z_in_range _ _ _ Hv).
  Qed.

  Lemma wps_contiguous_init up frame p base g Φ :
    contiguous_layout frame ->
    contiguous_empty frame p -∗ geometry_fields p base g -∗
    (∀ kv sv, ⌜val_to_Z kv i32 = Some (axis_position up (Z.of_nat (dimensions g)) (dimensions g))⌝ -∗
      ⌜val_to_Z sv i64 = Some (item_bytes g)⌝ -∗
      contiguous_run frame p kv sv -∗ geometry_fields p base g -∗
      WPs Goto "#3" {{ contiguous_blocks up frame, Φ }}) -∗
    WPs Goto "#2" {{ contiguous_blocks up frame, Φ }}.
  Proof.
    iIntros ((Ha & _)) "(Ha & Hk & Hs & Hd) Hview Hnext".
    iPoseProof (read_view_ndim _ p base g Ha) as "#Hdim".
    iPoseProof (read_item_width _ p base g Ha) as "#Hwidth".
    destruct up; contiguous_jump; wps_bind;
      iApply ("Hwidth" with "[$Ha $Hview]"); iIntros (sv Hsv) "[Ha Hview]";
      iApply (wps_store _ _ _ (IntOp i64) with "Hs").
    all: try exact (val_to_Z_length _ _ _ Hsv).
    all: iIntros (_) "Hs".
    - iApply (wps_axis_init _ _ _ true _ _ _ _ with "Hdim [$Ha $Hview] Hk").
      iIntros (kv Hkv _) "Hk [Ha Hview]".
      by iApply ("Hnext" with "[] [] [$Ha $Hk $Hs $Hd] Hview").
    - iApply (wps_axis_init _ _ _ false _ _ _ _ with "Hdim [$Ha $Hview] Hk").
      iIntros (kv Hkv _) "Hk [Ha Hview]".
      by iApply ("Hnext" with "[] [] [$Ha $Hk $Hs $Hd] Hview").
  Qed.

  Lemma wps_contiguous_explicit up frame p base g steps Φ :
    contiguous_layout frame -> valid_geometry g -> strides g = Some steps -> byte_count g <> 0 ->
    contiguous_empty frame p -∗ geometry_fields p base g -∗
    flag_exit (geometry_fields p base g) (in_order (contiguous_order up) g) Φ -∗
    WPs Goto "#2" {{ contiguous_blocks up frame, contiguous_post frame Φ }}.
  Proof.
    iIntros (Hl Hg Hsteps Hnz) "Hstate Hview HΦ".
    iDestruct (length_fits with "Hview") as %Hfits.
    set order := contiguous_order up.
    have Hup : Z.eqb order f_order = up by destruct up.
    pose proof (contiguous_steps g order steps Hg Hsteps Hnz Hfits) as (Hlen & Hsize & Hsafe).
    iDestruct (view_columns p base g Hg) as "(#Hshape & #Hsteps & _)".
    rewrite /in_order (proj2 (Z.eqb_neq _ _) Hnz) Hsteps.
    destruct (shape g) as [xs|] eqn:Hshape.
    2: { destruct Hg as [_ [_ Hvalid]]. rewrite Hshape in Hvalid.
         destruct Hvalid as [H _]. congruence. }
    change (length xs = dimensions g) in Hlen.
    iPoseProof (column_order _ _ order xs with "Hshape") as "#Hxs".
    iPoseProof (column_order _ _ order steps with "Hsteps") as "#Hss".
    rewrite !axis_position_start /axis_step Hlen Hsize Hup.
    iApply (wps_contiguous_init _ _ _ _ _ _ Hl with "Hstate Hview").
    iIntros (kv sv Hkv Hsv) "Hstate Hview".
    iApply (wps_contiguous_loop up frame p base g (fastest order xs) (fastest order steps)
       _ _ _ _ _ Hl Hkv Hsv _ _ Hsafe with "Hxs Hss Hstate Hview HΦ").
    Unshelve.
    - by rewrite fastest_length Hlen.
    - by rewrite !fastest_length Hlen Hsize.
  Qed.
End Loop.
