From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack Ssize BufferLayout BufferAccess TypeSpec.
From SnakeEyes.CPython Require Import Fields BufferFields BufferCode BufferStorage.

Local Open Scope string_scope.

Section Descriptor.
  Context `{!refinedcG Σ}.

  Definition fill_storage (p : loc) : iProp Σ :=
    ((p +ₗ 8) ↦|void*| ∗ p ↦|void*| ∗ (p +ₗ 16) ↦|it_layout i64| ∗
     (p +ₗ 32) ↦|it_layout i32| ∗ (p +ₗ 24) ↦|it_layout i64| ∗
     (p +ₗ 40) ↦|void*| ∗ (p +ₗ 36) ↦|it_layout i32| ∗ (p +ₗ 48) ↦|void*| ∗
     (p +ₗ 56) ↦|void*| ∗ (p +ₗ 64) ↦|void*| ∗ (p +ₗ 72) ↦|void*|)%I.

  Lemma storage_bounds p : view_space p -∗ loc_in_bounds p 80.
  Proof.
    iIntros "H". iDestruct "H" as (v Hv Hp) "Hv".
    iPoseProof (heap_mapsto_loc_in_bounds with "Hv") as "#Hb".
    change (length v = 80%nat) in Hv. by rewrite Hv.
  Qed.

  Lemma open_descriptor p : view_space p -∗ fill_storage p.
  Proof.
    rewrite /view_space /fill_storage !block_layout /=. iIntros "[%Hp Hfields]".
    rewrite (split_block _ 80 8 ltac:(lia)) /=.
    rewrite (split_block _ 72 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 64 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 56 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 48 4 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 44 4 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 40 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 32 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 24 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 16 8 ltac:(lia)) shift_loc_assoc /=.
    iDestruct "Hfields" as "(Ha & Hb & Hc & Hd & He & Hf & Hg & Hh & Hi & Hj & Hk)".
    iFrame. iPureIntro. repeat split; try done.
    all: match goal with
      | |- has_layout_loc (?base +ₗ ?n) ?ly =>
          let off := eval compute in (Z.to_nat n) in
          eapply has_layout_loc_trans'; [exact (has_layout_ly_offset base off _ Hp)|vm_compute; lia]
      end.
  Qed.

  Lemma wps_write_pointer blocks Φ a p name l v target s :
    has_layout_loc a void* -> is_Some (index_of (sl_members struct_opaque_buffer) name) ->
    p at{struct_opaque_buffer}ₗ name = l -> val_to_loc v = Some target ->
    loc_in_bounds p 80 -∗ a ↦ val_of_loc p -∗ l ↦|void*| -∗
    (a ↦ val_of_loc p -∗ pointer_cell l target -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_opaque_buffer} name) <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hname Hoffset Hv) "#Hp Ha Hl Hnext".
    iApply (wps_view_field _ _ _ _ _ _ PtrOp _ _ Ha Hname Hoffset
      with "Hp Ha Hl"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hl) "Ha Hl". iApply ("Hnext" with "Ha"). iExists v. by iFrame.
  Qed.

  Lemma wps_write_size blocks Φ a p name l v n s :
    has_layout_loc a void* -> is_Some (index_of (sl_members struct_opaque_buffer) name) ->
    p at{struct_opaque_buffer}ₗ name = l -> val_to_Z v i64 = Some n ->
    loc_in_bounds p 80 -∗ a ↦ val_of_loc p -∗ l ↦|it_layout i64| -∗
    (a ↦ val_of_loc p -∗ number l n -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_opaque_buffer} name) <-{IntOp i64} Val v; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hname Hoffset Hv) "#Hp Ha Hl Hnext".
    iApply (wps_view_field _ _ _ _ _ _ (IntOp i64) _ _ Ha Hname Hoffset
      with "Hp Ha Hl"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hl) "Ha Hl". iApply ("Hnext" with "Ha"). iExists v. by iFrame.
  Qed.

  Lemma wps_write_int blocks Φ a p name l v n s :
    has_layout_loc a void* -> is_Some (index_of (sl_members struct_opaque_buffer) name) ->
    p at{struct_opaque_buffer}ₗ name = l -> int_value v n ->
    loc_in_bounds p 80 -∗ a ↦ val_of_loc p -∗ l ↦|it_layout i32| -∗
    (a ↦ val_of_loc p -∗ integer_field l i32 n -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_opaque_buffer} name) <-{IntOp i32} Val v; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hname Hoffset Hv) "#Hp Ha Hl Hnext".
    iApply (wps_view_field _ _ _ _ _ _ (IntOp i32) _ _ Ha Hname Hoffset
      with "Hp Ha Hl"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hl) "Ha Hl". iApply ("Hnext" with "Ha"). iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_write_inline blocks Φ a p name source l cell n s :
    has_layout_loc a void* ->
    is_Some (index_of (sl_members struct_opaque_buffer) name) ->
    is_Some (index_of (sl_members struct_opaque_buffer) source) ->
    p at{struct_opaque_buffer}ₗ name = l -> p at{struct_opaque_buffer}ₗ source = cell ->
    loc_in_bounds p 80 -∗ a ↦ val_of_loc p -∗ pointer_cell l NULL_loc -∗
    (a ↦ val_of_loc p -∗ inline_array l cell n (Some [n]) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_opaque_buffer} name) <-{PtrOp}
       &((use{PtrOp} (Val a)) at{struct_opaque_buffer} source); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hname Hsrc Hoffset Hcell) "#Hp Ha Hl Hnext".
    wps_bind. iPoseProof (read_view_address a p source Hsrc Ha with "Hp") as "#Haddr".
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iPoseProof (cell_space with "Hl") as "Hl".
    iApply (wps_write_pointer _ _ _ _ _ _ _ cell _ Ha Hname Hoffset
       with "Hp Ha Hl"); first by rewrite val_to_of_loc; f_equal; exact Hcell.
    iIntros "Ha Hl". iApply ("Hnext" with "Ha"). iRight. by iFrame.
  Qed.
End Descriptor.
