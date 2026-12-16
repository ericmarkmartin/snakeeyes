From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Ssize Unary Indexed Branch TwoArgs.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy ArrayFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section First.
  Context `{!refinedcG Σ}.
  Implicit Types (Err R : iProp Σ) (data : text).

  Definition array_use first dec data R p :=
    (WP call_ptr first p {{ v, ⌜val_to_Z v u8 = Some (hd 0 data)⌝ ∗
      WP call_ptr dec p {{ _, R }} }})%I.

  (* Keep the new reference through the byte load, widen the unsigned
     result and release the reference before returning it to the caller. *)
  Theorem wp_array_first client new dec first src iv i data Err R :
    val_to_Z iv i64 = Some i ->
    fntbl_entry client (impl_client_array_first new dec first) -∗
    WP call_index new src iv {{ array_created Err (array_use first dec data R) }} -∗
    WP call_index client src iv {{ copy_result data Err R }}.
  Proof.
    iIntros (Hi) "Hfn Hnew".
    iApply (wp_indexed_frame (impl_client_array_first new dec first)
      "input" "length" _ _ _ _ _ eq_refl eq_refl Hi with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|r [|c [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hr & Hc & _)". copy_jump.
    iApply (wps_array_create _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hi
      with "Ha Hb Hc Hnew"). iSplit.
    - iIntros (v [Hv Hc]) "Ha Hb Hc Herr".
      copy_jump. copy_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      rewrite /indexed_post /indexed_locals /=. iFrame "Ha Hb Hr".
      iSplitL "Hc".
      { iSplitL; last done. iExists v. iFrame. iSplit; last done. iPureIntro. apply val_to_loc_length; eauto. }
      iLeft. by iFrame.
    - iIntros (p [Hp Hc]) "Ha Hb Hc Hfirst". copy_jump. wps_bind. iApply wp_operand.
      iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_wand with "Hfirst"). iIntros (v) "[%Hv Hdrop]".
      have Hrange : hd 0 data ∈ i32.
      { have Hfit := val_to_Z_in_range _ _ _ Hv.
        change (0 ≤ hd 0 data ≤ 255) in Hfit. change (-2^31 ≤ hd 0 data ≤ 2^31-1). lia. }
      destruct (val_of_Z_is_Some (val_to_byte_prov v) _ _ Hrange) as [word Hw].
      iApply (wp_cast_int _ _ _ _ _ _ _ Hv Hw). iNext.
      have Hword := val_to_of_Z _ _ _ _ Hw.
      iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hword).
      iIntros (Hr) "Hr". wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_wand with "Hdrop"). iIntros (u) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hr Hword with "Hr"). iIntros "Hr". iApply wps_return.
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hr Hword with "Hr") as "Hr".
      rewrite /indexed_post /indexed_locals /=. iFrame "Ha Hb Hr Hc". iRight. by iFrame.
  Qed.
End First.
