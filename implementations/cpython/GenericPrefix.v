From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ProtocolCode SequenceCheck GCType
  GenericCode GenericWorker.

Local Open Scope string_scope.

Section Prefix.
  Context `{!refinedcG Σ}.

  Definition worker_ready f h i bytes prefix p : iProp Σ :=
    (worker_input f h i ∗ worker_lengths f bytes prefix ∗ var_alloc f ↦|void*| ∗
      ⌜has_layout_loc (var_obj f) void*⌝ ∗ var_obj f ↦ val_of_loc p)%I.

  (* Plain types have neither GC links nor managed fields. The
     pointer arithmetic still executes with the actual zero prefix. *)
  Lemma wps_plain_prefix d f h i bytes p flags Φ :
    plain_flags flags -> has_layout_loc (var_alloc f) void* ->
    fntbl_entry (generic_feature d) impl_PyType_HasFeature -∗
    loc_in_bounds p 0 -∗ collector_flags h flags -∗
    var_alloc f ↦ val_of_loc p -∗ var_obj f ↦|void*| -∗
    worker_input f h i -∗ worker_lengths f bytes 0 -∗
    (collector_flags h flags -∗ worker_ready f h i bytes 0 p -∗
       WPs Goto "#4" {{ worker_blocks d f, Φ }}) -∗
    WPs Goto "#2" {{ worker_blocks d f, Φ }}.
  Proof.
    iIntros ([Hgc _] Hp) "Hfeature #Hbound Hflags Hp Ho [%Hargs [Ha Hb]] Hlen Hnext".
    iDestruct "Hlen" as (v u (Hs & Hv & Hk & Hu)) "[Hs Hk]".
    worker_jump. wps_bind. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hu with "Hk"). iIntros "Hk".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_offset _ _ p _ _ 0); [apply val_to_of_loc|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
    iIntros (Ho) "Ho". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hk Hu with "Hk"). iIntros "Hk".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    worker_jump. worker_jump. wps_bind.
    iPoseProof (read_local _ h (proj1 Hargs)) as "#Hread".
    iPoseProof (read_feature_bit _ _ _ h flags 14 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hread") as "#Hgc".
    iApply ("Hgc" with "[$Ha $Hflags]"). iIntros (r Hr) "[Ha Hflags]".
    change (val_to_Z r i32 = Some (bool_to_Z (feature flags 16384))) in Hr.
    rewrite Hgc in Hr. iApply (wps_if _ _ _ _ _ _ _ 0); first done. worker_jump.
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iApply ("Hnext" with "Hflags"). rewrite /worker_ready.
    iFrame "Hp Ho". iSplitL "Ha Hb"; first by iFrame.
    iSplit; last done. iExists v, u. by iFrame.
  Qed.
End Prefix.
