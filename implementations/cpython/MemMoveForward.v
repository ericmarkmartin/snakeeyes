From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import MemCopyModel MemMoveModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Forward.
  Context `{!refinedcG Σ}.
  Local Open Scope list_scope.

  (* The gap between the next write and next read has constant length.
     The first byte in the gap can be overwritten after each read. *)
  Lemma wps_move_forward a b l k dst src nv n bytes gap iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    (0 < length gap)%nat -> src = dst +ₗ length gap -> i + Z.of_nat (length bytes) = n ->
    a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦ iv -∗
    byte_address dst i ↦ (gap ++ bytes) -∗
    (∀ tail, ⌜length tail = length gap⌝ -∗
      a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      byte_address dst i ↦ (bytes ++ tail) -∗ Φ (val_of_loc dst)) -∗
    WPs Goto "ascending" {{ memmove_blocks a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk Hn. revert gap iv i.
    induction bytes as [|byte bytes IH]; intros gap iv i Hi Hgap Hsrc Htotal;
      iIntros "Ha Hb Hl Hk Hmem Hnext";
      move_jump; wps_bind; iApply wp_left_operand;
      iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"); iIntros "Hk";
      iApply wp_right_operand;
      iApply (wp_int_local _ _ _ _ _ Hl Hn with "Hl"); iIntros "Hl";
      iApply (wp_int_lt _ _ _ i n); [done|done| |done|done|]; iNext.
    - simpl in Htotal. rewrite bool_decide_false; last lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. move_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      iEval (rewrite app_nil_r) in "Hmem". by iApply ("Hnext" $! gap with "[] Ha Hb Hl Hk Hmem").
    - simpl in Htotal. rewrite bool_decide_true; last lia.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. move_jump.
      have Haddr : byte_address dst i +ₗ length gap = byte_address src i.
      { rewrite /byte_address !offset_loc_sz1 // Hsrc !shift_loc_assoc. f_equal. lia. }
      iEval (rewrite heap_mapsto_app Haddr) in "Hmem". iDestruct "Hmem" as "[Hgap Hsrc]".
      destruct gap as [|old gap]; first by simpl in Hgap; lia.
      iEval (rewrite heap_mapsto_cons) in "Hgap Hsrc".
      iDestruct "Hgap" as "[Hd Hgap]". iDestruct "Hsrc" as "[Hs Hsrc]".
      iApply (wps_copy_byte _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hi with "Ha Hb Hk Hd Hs").
      iIntros "Ha Hb Hk Hd Hs".
      have Hinc : i + 1 ∈ u64.
      { have [Hi' _] := val_to_Z_in_range _ _ _ Hi.
        have [_ Hn'] := val_to_Z_in_range _ _ _ Hn. split; lia. }
      iApply (wps_copy_increment _ _ _ _ _ _ Hk Hi Hinc with "Hk"). iIntros (u Hu) "Hk".
      have Hlen : length (gap ++ [byte]) = length (old :: gap) by rewrite length_app /=; lia.
      iApply (IH (gap ++ [byte]) u (i + 1) Hu ltac:(by rewrite Hlen)
        ltac:(by rewrite Hlen) ltac:(lia) with "Ha Hb Hl Hk [Hgap Hs Hsrc]").
      { have Hnext : byte_address dst (i + 1) +ₗ length gap = byte_address src i.
        { rewrite byte_address_step shift_loc_assoc -Haddr length_cons. f_equal. lia. }
        rewrite -app_assoc heap_mapsto_app Hnext byte_address_step /= (heap_mapsto_cons _ _ bytes). by iFrame. }
      iIntros (tail Htail) "Ha Hb Hl Hk Hmem".
      iApply ("Hnext" $! tail with "[] Ha Hb Hl Hk [Hd Hmem]"); first by rewrite Htail Hlen.
      cbn [app]. rewrite (heap_mapsto_cons _ _ (bytes ++ tail)) -byte_address_step. by iFrame.
  Qed.
End Forward.
