From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame ListRepeatCode RepeatProbe.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record repeat_list := RepeatList {
  rl_locked : loc; rl_newref : loc; rl_oom : loc; rl_size : loc; rl_add : loc;
  rl_copy : loc; rl_clear : loc; rl_resize : loc
}.

Definition locked_repeat l :=
  impl_list_inplace_repeat_lock_held (rl_oom l) (rl_size l) (rl_add l) (rl_copy l)
    (rl_clear l) (rl_resize l).

Definition list_repeat_slot l := impl_list_inplace_repeat (rl_newref l) (rl_locked l).

Section Slot.
  Context `{!refinedcG Σ}.

  Definition repeat_success l p (Φ : val -> iProp Σ) :=
    (WP call_ptr (rl_newref l) p {{ v, ⌜v = val_of_loc p⌝ ∗ Φ v }})%I.

  Definition repeat_status l p Φ v :=
    ((⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
     (⌜val_to_Z v i32 = Some 0%Z⌝ ∗ repeat_success l p Φ))%I.

  Local Lemma wps_slot_return l a b self ret q Φ :
    a ↦|void*| -∗ b ↦|it_layout i64| -∗ self ↦|void*| -∗ ret ↦|void*| -∗
    Φ (val_of_loc q) -∗
    WPs (Val ret <-{PtrOp} Val q; Goto "#1")
      {{ indexed_blocks (list_repeat_slot l) "_self" "n" a b [self; ret],
         indexed_post (list_repeat_slot l) a b [self; ret] (repeat_result Φ) }}.
  Proof.
    iIntros "Ha Hb Hself Hret HΦ".
    iApply (wps_store _ _ _ PtrOp with "Hret"); first apply val_of_loc_n_length.
    iIntros (Hret) "Hret". indexed_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Hret with "Hret"). iIntros "Hret". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hret with "Hret") as "Hret".
    rewrite /indexed_post /indexed_locals /=. iFrame.
    iPureIntro. exists q. apply val_to_of_loc.
  Qed.

  (* CPython returns NULL on a negative status. Success causes the
     wrapper to retain its receiver after all effects of the locked call. *)
  Theorem wp_list_inplace_repeat l api p iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (list_repeat_slot l) -∗
    WP call_index (rl_locked l) p iv {{ repeat_status l p Φ }} -∗
    WP call_index api p iv {{ repeat_result Φ }}.
  Proof.
    iIntros (Hi) "Hapi Hcall".
    iApply (wp_indexed_frame (list_repeat_slot l) "_self" "n" _ _ _ _ _ eq_refl eq_refl Hi
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|self [|ret [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hself & Hret & _)".
    indexed_jump. iPoseProof (read_local a p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hself"); first apply val_of_loc_n_length.
    iIntros (Hself) "Hself". wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hself with "Hself"). iIntros "Hself".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "[[%Hv HΦ]|[%Hv Hnew]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
      iPoseProof (forget_pointer _ _ Hself with "Hself") as "Hself".
      by iApply (wps_slot_return with "Ha Hb Hself Hret HΦ").
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      iPoseProof (read_local self p Hself) as "#Hread".
      iPoseProof (read_cast with "Hread") as "#Hreceiver".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Hreceiver" with "Hself"). iIntros "Hself".
      iPoseProof (forget_pointer _ _ Hself with "Hself") as "Hself".
      iApply (wp_wand with "Hnew"). iIntros (r) "[-> HΦ]".
      by iApply (wps_slot_return with "Ha Hb Hself Hret HΦ").
  Qed.
End Slot.
