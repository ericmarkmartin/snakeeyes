From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Branch Stack StackPair PointerArray.
From SnakeEyes.CPython Require Import ListReverseCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma slice_bound base (n : nat) (i : Z) :
    0 ≤ i ≤ n -> loc_in_bounds base (ly_size (void*) * n) -∗
    loc_in_bounds (base offset{void*}ₗ i) 0.
  Proof.
    intros Hi. apply loc_in_bounds_offset; first done.
    all: unfold offset_loc, shift_loc; cbn [fst snd]; change (ly_size (void*)) with 8%nat; unfold addr; lia.
  Qed.

  Lemma wps_slice_inc Q Φ a lo s :
    has_layout_loc a void* ->
    loc_in_bounds (lo offset{void*}ₗ 1) 0 -∗ a ↦ val_of_loc lo -∗
    (a ↦ val_of_loc (lo offset{void*}ₗ 1) -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val a <-{PtrOp} (use{PtrOp} (Val a)) at_offset{void*, PtrOp, IntOp i32} (i2v 1 i32);
      s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "#Hlo Ha Hs". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Hlo"); [apply val_to_of_loc|done|]. iNext.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length. iIntros "_". done.
  Qed.

  Lemma wps_slice_dec Q Φ a hi s :
    has_layout_loc a void* ->
    loc_in_bounds (hi offset{void*}ₗ (-1)) 0 -∗ a ↦ val_of_loc hi -∗
    (a ↦ val_of_loc (hi offset{void*}ₗ (-1)) -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val a <-{PtrOp} (use{PtrOp} (Val a)) at_neg_offset{void*, PtrOp, IntOp i32} (i2v 1 i32);
      s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "#Hhi Ha Hs". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_neg_offset _ _ _ _ _ 1 with "Hhi"); [apply val_to_of_loc|done|]. iNext.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length. iIntros "_". done.
  Qed.

  Lemma wps_slice_swap Q Φ a b m lo hi x y s :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc lo void* -> has_layout_loc hi void* ->
    a ↦ val_of_loc lo -∗ b ↦ val_of_loc hi -∗ m ↦|void*| -∗
    lo ↦ val_of_loc x -∗ hi ↦ val_of_loc y -∗
    (a ↦ val_of_loc lo -∗ b ↦ val_of_loc hi -∗ m ↦|void*| -∗
     lo ↦ val_of_loc y -∗ hi ↦ val_of_loc x -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val m <-{PtrOp} use{PtrOp} (!{PtrOp} (Val a));
          !{PtrOp} (Val a) <-{PtrOp} use{PtrOp} (!{PtrOp} (Val b));
          !{PtrOp} (Val b) <-{PtrOp} use{PtrOp} (Val m);
          s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha Hb Hlo Hhi) "Ha Hb Hm Hx Hy Hs".
    wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hlo with "Hx"). iIntros "Hx".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind.
    wp_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hhi with "Hy"). iIntros "Hy".
    set vy := val_of_loc y. wps_bind. subst vy. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Hlo with "Hx") as "Hx".
    iApply (wps_store _ _ _ PtrOp with "Hx"); first apply val_of_loc_n_length.
    iIntros "_ Hx". wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    set vx := val_of_loc x. wps_bind. subst vx. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hhi with "Hy") as "Hy".
    iApply (wps_store _ _ _ PtrOp with "Hy"); first apply val_of_loc_n_length.
    iIntros "_ Hy". iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    by iApply ("Hs" with "Ha Hb Hm Hx Hy").
  Qed.

  Definition reverse_blocks := pair_local_blocks impl_reverse_slice "lo" "hi" "t".

  Lemma wps_slice_test a b m lo hi Φ :
    has_layout_loc a void* -> has_layout_loc b void* -> lo.1 = hi.1 ->
    loc_in_bounds lo 0 -∗ loc_in_bounds hi 0 -∗
    a ↦ val_of_loc lo -∗ b ↦ val_of_loc hi -∗
    (alloc_alive_loc lo ∧
     (a ↦ val_of_loc lo -∗ b ↦ val_of_loc hi -∗
      WPs Goto (if bool_decide (lo.2 < hi.2) then "#2" else "#3")
        {{ reverse_blocks a b m, Φ }})) -∗
    WPs Goto "#1" {{ reverse_blocks a b m, Φ }}.
  Proof.
    iIntros (Ha Hb Hprov) "#Hlo #Hhi Ha Hb Hs".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    set vlo := val_of_loc lo. wp_bind. subst vlo.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop _ _ _ _ _ lo hi (bool_decide (lo.2 < hi.2)) i32 with "Hlo Hhi");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|by rewrite bool_decide_true|].
    iSplit. { iDestruct "Hs" as "[$ _]". }
    iSplit. { iApply (alloc_alive_loc_mono _ _ Hprov). iDestruct "Hs" as "[$ _]". }
    iNext. iDestruct "Hs" as "[_ Hs]".
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (lo.2 < hi.2)); by iApply ("Hs" with "Ha Hb").
  Qed.
End Loop.
