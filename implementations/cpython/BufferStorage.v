From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Stack Ssize BufferLayout BufferAccess TypeSpec.
From SnakeEyes.CPython Require Import Fields BufferCode.

Local Open Scope string_scope.

Section Storage.
  Context `{!refinedcG Σ}.

  Definition byte_block (p : loc) (n : nat) : iProp Σ := (∃ v, ⌜length v = n⌝ ∗ p ↦ v)%I.

  (* The five words after ndim are supplied by the exporter. On
     release their contents may no longer point to live storage. *)
  Definition view_suffix p : iProp Σ := byte_block (p +ₗ 40) 40.

  Definition release_space p : iProp Σ :=
    (loc_in_bounds p 80 ∗ p ↦|void*| ∗ (p +ₗ 8) ↦|void*| ∗
     byte_block (p +ₗ 16) 64)%I.

  Lemma block_layout p ly :
    p ↦|ly| ⊣⊢ ⌜has_layout_loc p ly⌝ ∗ byte_block p (ly_size ly).
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (v Hv Hp) "Hv".
      iSplit; first done. iExists v. by iFrame.
    - iIntros "[%Hp H]". iDestruct "H" as (v Hv) "Hv". iExists v. by iFrame.
  Qed.

  Lemma split_block p (n m : nat) :
    (m <= n)%nat ->
    byte_block p n ⊣⊢ byte_block p m ∗ byte_block (p +ₗ m) (n - m).
  Proof.
    intros Hle. iSplit.
    - iIntros "H". iDestruct "H" as (v Hv) "Hv".
      have Hpre : length (take m v) = m by rewrite length_take Hv Nat.min_l.
      rewrite -(take_drop m v) heap_mapsto_app Hpre.
      iDestruct "Hv" as "[Hpre Hpost]". iSplitL "Hpre".
      + iExists (take m v). by iFrame.
      + iExists (drop m v). iFrame. by rewrite length_drop Hv.
    - iIntros "[Hpre Hpost]". iDestruct "Hpre" as (v Hv) "Hv".
      iDestruct "Hpost" as (u Hu) "Hu". iExists (v ++ u)%list.
      rewrite heap_mapsto_app Hv. iFrame. iPureIntro. rewrite length_app Hv Hu. lia.
  Qed.

  Lemma cell_space p q : pointer_cell p q -∗ p ↦|void*|.
  Proof.
    iIntros "H". iDestruct "H" as (v [Hp Hv]) "Hv". iExists v. iFrame.
    iSplit; last done. iPureIntro. exact (val_to_loc_length v (ex_intro _ q Hv)).
  Qed.

  Lemma field_block p it n :
    integer_field p it n -∗ byte_block p (ly_size (it_layout it)).
  Proof.
    iIntros "[_ H]". iDestruct "H" as (v Hv) "Hv".
    iExists v. iFrame. iPureIntro. exact (val_to_Z_length _ _ _ Hv).
  Qed.

  Lemma recover_space p h base len size ro dim :
    loc_in_bounds p 80 -∗ pointer_cell p base -∗ pointer_cell (p +ₗ 8) h -∗
    number (p +ₗ 16) len -∗ number (p +ₗ 24) size -∗
    integer_field (p +ₗ 32) i32 ro -∗ integer_field (p +ₗ 36) i32 dim -∗
    view_suffix p -∗ release_space p.
  Proof.
    iIntros "#Hp Hbuf Hobj Hlen Hsize Hro Hdim Hrest".
    iPoseProof (cell_space with "Hbuf") as "Hbuf".
    iPoseProof (cell_space with "Hobj") as "Hobj".
    iPoseProof (number_layout with "Hlen") as "Hlen".
    iPoseProof (number_layout with "Hsize") as "Hsize".
    iPoseProof (field_block with "Hro") as "Hro".
    iPoseProof (field_block with "Hdim") as "Hdim".
    iFrame "Hp Hbuf Hobj". rewrite !block_layout.
    iDestruct "Hlen" as "[_ Hlen]". iDestruct "Hsize" as "[_ Hsize]".
    rewrite (split_block _ 64 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 56 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 48 4 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 44 4 ltac:(lia)) shift_loc_assoc /=. by iFrame.
  Qed.

  Lemma close_cleared p :
    p ↦|void*| -∗ (p +ₗ 8) ↦ val_of_loc NULL_loc -∗ byte_block (p +ₗ 16) 64 -∗
    cleared_view p.
  Proof.
    iIntros "Hbuf Hobj Hrest". iDestruct "Hbuf" as (buf Hbuf Hp) "Hbuf".
    change (length buf = 8%nat) in Hbuf.
    iDestruct "Hrest" as (rest Hrest) "Hrest".
    have Hnull : length (val_of_loc NULL_loc) = 8%nat := val_of_loc_n_length _ _.
    iExists (buf ++ val_of_loc NULL_loc ++ rest)%list.
    iSplit.
    - iPureIntro. split.
      + rewrite /has_layout_val !length_app Hbuf Hrest Hnull. done.
      + split; first exact Hp.
        rewrite (drop_app_length' _ _ _ (eq_sym Hbuf)).
        rewrite (take_app_length' _ _ _ (eq_sym Hnull)). apply val_to_of_loc.
    - rewrite !heap_mapsto_app Hbuf Hnull shift_loc_assoc. by iFrame.
  Qed.

  Lemma wps_view_field blocks Φ a p name l ot v s :
    has_layout_loc a void* -> is_Some (index_of (sl_members struct_opaque_buffer) name) ->
    p at{struct_opaque_buffer}ₗ name = l -> has_layout_val v (ot_layout ot) ->
    loc_in_bounds p 80 -∗ a ↦ val_of_loc p -∗ l ↦|ot_layout ot| -∗
    (⌜has_layout_loc l (ot_layout ot)⌝ -∗ a ↦ val_of_loc p -∗ l ↦ v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_opaque_buffer} name) <-{ot} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hname Hoffset Hv) "#Hp Ha Hl Hnext". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ p struct_opaque_buffer with "Hp"); [apply val_to_of_loc|done|].
    iNext. rewrite Hoffset. iApply (wps_store _ _ _ ot _ _ Hv with "Hl"). iIntros (Hl) "Hl".
    by iApply ("Hnext" with "[] Ha Hl").
  Qed.

  Lemma wps_clear_owner blocks Φ a p s :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ release_space p -∗
    (a ↦ val_of_loc p -∗ cleared_view p -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_opaque_buffer} "obj") <-{PtrOp} Val NULL_loc; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Ha (#Hp & Hbuf & Hobj & Hrest) Hnext".
    iApply (wps_view_field _ _ _ p "obj" (p +ₗ 8) PtrOp _ _ Ha with "Hp Ha Hobj");
      [by eexists|done|apply val_of_loc_n_length|].
    iIntros (_) "Ha Hobj". iApply ("Hnext" with "Ha").
    by iApply (close_cleared with "Hbuf Hobj Hrest").
  Qed.
End Storage.
