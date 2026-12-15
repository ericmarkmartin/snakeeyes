From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack BufferLayout.
From SnakeEyes.CPython Require Import GeometryCode BufferVectors BufferAxis BufferColumns
  BufferWalk BufferFields BufferAddress.

Local Open Scope string_scope.

Record traversal_frame := Traverse {
  view_arg : loc;
  indices_arg : loc;
  axis_index : loc;
  cursor : loc;
}.

Definition traversal_layout frame :=
  has_layout_loc (view_arg frame) void* /\ has_layout_loc (indices_arg frame) void* /\
  has_layout_loc (axis_index frame) (it_layout i32) /\ has_layout_loc (cursor frame) void*.

Definition traversal_blocks frame :=
  subst_stmt [("view", val_of_loc (view_arg frame)); ("indices", val_of_loc (indices_arg frame));
    ("i", val_of_loc (axis_index frame)); ("pointer", val_of_loc (cursor frame))]
    <$> f_code impl_PyBuffer_GetPointer.

Ltac traversal_jump :=
  iApply wps_goto;
    [rewrite /traversal_blocks lookup_fmap /impl_PyBuffer_GetPointer;
     cbn [f_code]; repeat (rewrite lookup_insert_ne; last by discriminate);
     rewrite lookup_insert; done
    |iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Step.
  Context `{!refinedcG Σ}.

  Definition traversal_state frame p q kv here : iProp Σ :=
    (view_arg frame ↦ val_of_loc p ∗ indices_arg frame ↦ val_of_loc q ∗
     axis_index frame ↦ kv ∗ cursor frame ↦ val_of_loc here)%I.

  Lemma wps_traversal_test frame p q kv i here base g left Φ :
    traversal_layout frame -> val_to_Z kv i32 = Some i ->
    i = axis_position true (Z.of_nat (dimensions g)) left ->
    traversal_state frame p q kv here -∗ geometry_fields p base g -∗
    (traversal_state frame p q kv here -∗ geometry_fields p base g -∗
      WPs Goto (if bool_decide (left <> 0%nat) then "#2" else "#3")
      {{ traversal_blocks frame, Φ }}) -∗
    WPs Goto "#1" {{ traversal_blocks frame, Φ }}.
  Proof.
    iIntros ((Ha & _ & Hk & _) Hkv Hpos) "(Ha & Hb & Hk & Hcur) Hview Hnext".
    iPoseProof (read_view_ndim _ p base g Ha) as "#Hdim".
    iPoseProof (read_axis_guard _ _ _ _ _ _ _ _ Hk Hkv Hpos with "Hdim") as "#Hguard".
    traversal_jump. wps_bind. iApply ("Hguard" with "[$Hk $Ha $Hview]").
    iIntros (v Hv) "[Hk [Ha Hview]]". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (bool_decide (left <> 0%nat)); by iApply ("Hnext" with "[$Ha $Hb $Hk $Hcur] Hview").
  Qed.

  Lemma wps_hop frame p q i kv here next R f subs Φ :
    traversal_layout frame -> val_to_Z kv i32 = Some i -> subs <> Some [] ->
    loc_in_bounds p 80 -∗ column_loan R (p +ₗ 64) i 1 subs -∗
    traversal_state frame p q kv here -∗ R -∗ pointer_hop f here (sub_head subs) next -∗
    (traversal_state frame p q kv next -∗ R -∗ pointer_hop f here (sub_head subs) next -∗
      WPs Goto "#4" {{ traversal_blocks frame, Φ }}) -∗
    WPs Goto (if Z.ltb (sub_head subs) 0 then "#6" else "#5") {{ traversal_blocks frame, Φ }}.
  Proof.
    iIntros ((Ha & Hb & Hk & Hcur) Hkv Hsubs) "#Hp #Hsub Hstate HR Hhop Hnext".
    destruct (Z.ltb (sub_head subs) 0) eqn:Htest.
    - traversal_jump. rewrite /pointer_hop Htest. iDestruct "Hhop" as %->.
      by iApply ("Hnext" with "Hstate HR []").
    - destruct subs as [[|extra ns]|]; [done| |discriminate].
      iDestruct "Hstate" as "(Ha & Hb & Hk & Hcur)". traversal_jump. wps_bind.
      iApply (wp_indirect_address _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hk Hcur Hkv Htest
        with "Hp Hsub Ha Hk Hcur HR Hhop").
      iIntros "Ha Hk Hcur HR Hhop".
      iPoseProof (forget_pointer _ _ Hcur with "Hcur") as "Hcur".
      iApply (wps_store _ _ _ PtrOp with "Hcur"); first apply val_of_loc_n_length.
      iIntros (_) "Hcur". by iApply ("Hnext" with "[$Ha $Hb $Hk $Hcur] HR Hhop").
  Qed.

  Lemma wps_traversal_step frame p q i kv here next base g f x k s ss subs left Φ :
    traversal_layout frame -> val_to_Z kv i32 = Some i ->
    i = axis_position true (Z.of_nat (dimensions g)) (S left) ->
    (s * x)%Z ∈ i64 -> subs <> Some [] ->
    column_loan (geometry_fields p base g) (p +ₗ 56) i 1 (Some (s :: ss)) -∗
    column_loan (geometry_fields p base g) (p +ₗ 64) i 1 subs -∗
    loc_in_bounds (here +ₗ (s * x)%Z) 0 -∗
    traversal_state frame p q kv here -∗ geometry_fields p base g -∗
    axis_number f (axis_address q i) x -∗ pointer_hop k (here +ₗ (s * x)%Z) (sub_head subs) next -∗
    (∀ v, ⌜val_to_Z v i32 = Some (i + 1)%Z⌝ -∗
      traversal_state frame p q v next -∗ geometry_fields p base g -∗
      axis_number f (axis_address q i) x -∗ pointer_hop k (here +ₗ (s * x)%Z) (sub_head subs) next -∗
      WPs Goto "#1" {{ traversal_blocks frame, Φ }}) -∗
    WPs Goto "#2" {{ traversal_blocks frame, Φ }}.
  Proof.
    iIntros (Hl Hkv Hpos Hmul Hsubs) "#Hsteps #Hsubs #Hnext (Ha & Hb & Hk & Hcur) Hview Hx Hhop Hloop".
    pose proof Hl as (Ha & Hb & Hk & Hcur).
    iDestruct (view_bounds with "Hview") as "#Hp".
    iDestruct (dimensions_fit with "Hview") as %Hdim.
    traversal_jump. wps_bind.
    iApply (wp_add_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hcur Hkv Hmul
      with "Hp Hnext Hsteps Ha Hb Hk Hcur Hview Hx").
    iIntros "Ha Hb Hk Hcur Hview Hx".
    iPoseProof (forget_pointer _ _ Hcur with "Hcur") as "Hcur".
    iApply (wps_store _ _ _ PtrOp with "Hcur"); first apply val_of_loc_n_length.
    iIntros (_) "Hcur". wps_bind.
    iPoseProof (read_indirect_test _ _ _ _ _ _ _ Ha Hk Hkv Hsubs with "Hp Hsubs") as "#Htest".
    iApply ("Htest" with "[$Ha $Hk $Hview]"). iIntros (v Hv) "(Ha & Hk & Hview)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iAssert (WPs Goto (if Z.ltb (sub_head subs) 0 then "#6" else "#5")
      {{ traversal_blocks frame, Φ }})%I with "[Ha Hb Hk Hcur Hview Hx Hhop Hloop]" as "Hbranch";
      last by destruct (Z.ltb (sub_head subs) 0).
    iApply (wps_hop _ _ _ _ _ _ _ _ _ _ _ Hl Hkv Hsubs
      with "Hp Hsubs [$Ha $Hb $Hk $Hcur] Hview Hhop").
    iIntros "(Ha & Hb & Hk & Hcur) Hview Hhop". traversal_jump. traversal_jump.
    iApply (wps_axis_advance _ _ _ _ _ true _ _ _ Hk Hkv Hdim Hpos with "Hk").
    iIntros (u Hu) "Hk". by iApply ("Hloop" with "[] [$Ha $Hb $Hk $Hcur] Hview Hx Hhop").
  Qed.
End Step.
