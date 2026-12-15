From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ProtocolCode SequenceCheck GCType GCLinks GCAllocRaw
  GenericCode GenericWorker GenericPrefix.

Local Open Scope string_scope.

Section Prefix.
  Context `{!refinedcG Σ}.

  Lemma wps_worker_link d f h i bytes p flags (P : iProp Σ) Φ :
    feature flags 16384 = true ->
    fntbl_entry (generic_feature d) impl_PyType_HasFeature -∗
    worker_ready f h i bytes 16 p -∗ collector_flags h flags -∗
    WP call_ptr (generic_link d) p {{ _, P }} -∗
    (P -∗ collector_flags h flags -∗ worker_ready f h i bytes 16 p -∗
       WPs Goto "#4" {{ worker_blocks d f, Φ }}) -∗
    WPs Goto "#3" {{ worker_blocks d f, Φ }}.
  Proof.
    iIntros (Hgc) "Hfeature ([%Hargs [Ha Hb]] & Hlens & Hp & %Ho & Ho) Hflags Hcall Hnext".
    worker_jump. wps_bind.
    iPoseProof (read_local _ h (proj1 Hargs)) as "#Hread".
    iPoseProof (read_feature_bit _ _ _ h flags 14 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hread") as "#Hgc".
    iApply ("Hgc" with "[$Ha $Hflags]"). iIntros (r Hr) "[Ha Hflags]".
    change (val_to_Z r i32 = Some (bool_to_Z (feature flags 16384))) in Hr.
    rewrite Hgc in Hr. iApply (wps_if _ _ _ _ _ _ _ 1); first done. worker_jump.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ho with "Ho"). iIntros "Ho".
    iApply (wp_wand with "Hcall"). iIntros (v) "HP".
    iApply wps_exprs. iApply step_fupd_intro => //. iNext.
    iApply ("Hnext" with "HP Hflags"). rewrite /worker_ready /worker_input. by iFrame.
  Qed.

  (* The two stores target exactly the 16-byte GC preheader. They
     precede _PyObject_GC_Link and are outside the later memset. *)
  Lemma wps_gc_prefix d f h i bytes p Φ :
    has_layout_loc (var_alloc f) void* ->
    var_alloc f ↦ val_of_loc (gc_head p) -∗ var_obj f ↦|void*| -∗
    worker_input f h i -∗ worker_lengths f bytes 16 -∗ prefix_space p -∗
    (prefix_space p -∗ worker_ready f h i bytes 16 p -∗
       WPs Goto "#3" {{ worker_blocks d f, Φ }}) -∗
    WPs Goto "#2" {{ worker_blocks d f, Φ }}.
  Proof.
    iIntros (Hp) "Hp Ho Hinput Hlen (#Hbound & Hnext & Hprev) Hcontinue".
    iDestruct "Hlen" as (v u (Hs & Hv & Hk & Hu)) "[Hs Hk]".
    iPoseProof (read_local _ (gc_head p) Hp) as "#Hmem".
    iPoseProof (read_cast with "Hmem") as "#Hcast".
    worker_jump. wps_bind. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hu with "Hk"). iIntros "Hk".
    iApply wp_right_operand. iApply ("Hmem" with "Hp"). iIntros "Hp".
    iApply (wp_ptr_offset _ _ (gc_head p) _ _ 16); [apply val_to_of_loc|done| |].
    { rewrite offset_loc_sz1; last done. iApply (loc_in_bounds_offset with "Hbound"); first done.
      all: destruct (gc_head p); simpl; lia. }
    iNext. rewrite offset_loc_sz1; last done. fold (gc_object (gc_head p)).
    rewrite gc_object_head. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
    iIntros (Ho) "Ho". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hk Hu with "Hk"). iIntros "Hk".
    iApply (wps_if _ _ _ _ _ _ _ 16); first done. worker_jump.
    wps_bind. iApply wp_right_operand. iApply ("Hcast" with "Hp"). iIntros "Hp".
    iApply (wp_ptr_offset _ _ (gc_head p) _ _ 0); [apply val_to_of_loc|done| |].
    { rewrite offset_loc_0. iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iNext. rewrite offset_loc_0.
    iApply (wps_store _ _ _ PtrOp with "Hnext"); first apply val_of_loc_n_length.
    iIntros (Hnext) "Hnext". wps_bind. iApply wp_right_operand.
    iApply ("Hcast" with "Hp"). iIntros "Hp".
    iApply (wp_ptr_offset _ _ (gc_head p) _ _ 1); [apply val_to_of_loc|done| |].
    { iApply (loc_in_bounds_offset with "Hbound"); first done.
      all: destruct (gc_head p); simpl; change (ly_size void*) with 8%nat; lia. }
    iNext. iApply (wps_store _ _ _ PtrOp with "Hprev"); first apply val_of_loc_n_length.
    iIntros (Hprev) "Hprev".
    iPoseProof (forget_pointer _ _ Hnext with "Hnext") as "Hnext".
    iPoseProof (forget_pointer _ _ Hprev with "Hprev") as "Hprev".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iApply ("Hcontinue" with "[$Hbound $Hnext $Hprev]").
    rewrite /worker_ready. iFrame "Hinput Hp Ho". iSplit; last done. iExists v, u. by iFrame.
  Qed.
End Prefix.
