From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import MemCopyModel MemMoveModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Open Scope list_scope.

Section Backward.
  Context `{!refinedcG Σ}.

  (* Move towards lower indices. The gap now ends immediately after
     the next destination and gains a source byte at its left edge. *)
  Lemma wps_move_backward a b l k dst src nv bytes gap iv (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z iv u64 = Some (Z.of_nat (length bytes)) ->
    (0 < length gap)%nat -> dst = src +ₗ length gap ->
    a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦ iv -∗
    src ↦ (bytes ++ gap) -∗
    (∀ head, ⌜length head = length gap⌝ -∗
      a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      src ↦ (head ++ bytes) -∗ Φ (val_of_loc dst)) -∗
    WPs Goto "descending" {{ memmove_blocks a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk. revert gap iv.
    induction bytes as [|byte bytes IH] using rev_ind; intros gap iv Hi Hgap Hdst;
      iIntros "Ha Hb Hl Hk Hmem Hnext"; move_jump; wps_bind;
      iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"); iIntros "Hk";
      iApply (wps_if _ _ _ _ _ _ _ _ Hi).
    - move_jump. wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wps_return. iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      iApply ("Hnext" $! gap with "[] Ha Hb Hl Hk [Hmem]"); first done. by rewrite app_nil_r.
    - have Hpos : 0 < Z.of_nat (length (bytes ++ [byte])) by rewrite length_app /=; lia.
      rewrite bool_decide_true; last lia. move_jump.
      iApply (wps_copy_decrement _ _ _ _ _ _ Hk Hi Hpos with "Hk").
      iIntros (u Hu) "Hk".
      replace (Z.of_nat (length (bytes ++ [byte])) - 1)
        with (Z.of_nat (length bytes)) in Hu by (rewrite length_app /=; lia).
      destruct (@exists_last _ gap ltac:(intros ->; simpl in Hgap; lia)) as [rest [old ->]].
      have Hread : src +ₗ length bytes = byte_address src (length bytes).
      { by rewrite /byte_address offset_loc_sz1. }
      have Hwrite : src +ₗ length (bytes ++ [byte]) +ₗ length rest =
        byte_address dst (length bytes).
      { rewrite /byte_address offset_loc_sz1 // Hdst !shift_loc_assoc !length_app /=.
        f_equal. lia. }
      iEval (rewrite heap_mapsto_app (heap_mapsto_app _ bytes) (heap_mapsto_app _ rest)
        Hread Hwrite) in "Hmem".
      iDestruct "Hmem" as "((Hprefix & Hs) & Hrest & Hd)".
      iApply (wps_copy_byte _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hu with "Ha Hb Hk Hd Hs").
      iIntros "Ha Hb Hk Hd Hs".
      have Hlen : length ([byte] ++ rest) = length (rest ++ [old])
        by rewrite !length_app /=; lia.
      iApply (IH ([byte] ++ rest) u Hu ltac:(by rewrite Hlen) ltac:(by rewrite Hlen)
        with "Ha Hb Hl Hk [Hprefix Hs Hrest]").
      { rewrite app_assoc heap_mapsto_app (heap_mapsto_app _ bytes) Hread. by iFrame. }
      iIntros (head Hhead) "Ha Hb Hl Hk Hmem".
      iApply ("Hnext" $! head with "[] Ha Hb Hl Hk [Hd Hmem]"); first by rewrite Hhead Hlen.
      have Haddr : src +ₗ length (head ++ bytes) = byte_address dst (length bytes).
      { rewrite /byte_address offset_loc_sz1 // Hdst shift_loc_assoc length_app Hhead Hlen.
        by rewrite Nat2Z.inj_add. }
      rewrite (app_assoc head bytes [byte]) (heap_mapsto_app src (head ++ bytes)) Haddr. by iFrame.
  Qed.
End Backward.
