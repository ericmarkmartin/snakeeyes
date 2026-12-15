From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame SequenceProbe
  ListRepeatSlot ListConcatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition list_concat_slot l extend := impl_list_inplace_concat (rl_newref l) extend.

Section Slot.
  Context `{!refinedcG Σ}.

  (* Both list slots retain their receiver on a zero status and return
     NULL on a negative status. Only the extension call differs. *)
  Theorem wp_list_inplace_concat l extend api p q Φ :
    fntbl_entry api (list_concat_slot l extend) -∗
    WP call_pair extend p q {{ repeat_status l p Φ }} -∗
    WP call_pair api p q {{ pointer_result Φ }}.
  Proof.
    iIntros "Hapi Hcall".
    iApply (wp_pair_frame (list_concat_slot l extend) "_self" "other" _ _ _ _ eq_refl eq_refl
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|self [|? ?]]; try discriminate.
    iDestruct "Hlocals" as "[Hself _]".
    indexed_jump. iPoseProof (read_local a p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hself"); first apply val_of_loc_n_length.
    iIntros (Hself) "Hself". wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hself with "Hself"). iIntros "Hself".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "[[%Hv HΦ]|[%Hv Hnew]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
      iApply wps_return. iPoseProof (forget_pointer _ _ Hself with "Hself") as "Hself".
      rewrite /pair_post /indexed_locals /pointer_result /=. iFrame.
      iPureIntro. exists NULL_loc. apply val_to_of_loc.
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump. indexed_jump.
      iPoseProof (read_local self p Hself) as "#Hread".
      iPoseProof (read_cast with "Hread") as "#Hreceiver".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Hreceiver" with "Hself"). iIntros "Hself".
      iPoseProof (forget_pointer _ _ Hself with "Hself") as "Hself".
      iApply (wp_wand with "Hnew"). iIntros (r) "[-> HΦ]". iApply wps_return.
      rewrite /pair_post /indexed_locals /pointer_result /=. iFrame.
      iPureIntro. exists p. apply val_to_of_loc.
  Qed.
End Slot.
