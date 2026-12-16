From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack StackPair Branch IntBranch
  Binding CheckedPointer FallibleBuild.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope string_scope.

Section Witness.
  Context `{!refinedcG Σ}.
  Local Open Scope Z_scope.

  Local Ltac witness_jump :=
    iApply wps_goto; [by rewrite /pair_local_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Local Ltac witness_close Ha Hb Hm :=
    iApply wps_return;
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha";
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb";
    iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm"; by iFrame.

  Definition witness_call fill q cell p := call_three fill p (val_of_loc q) cell.

  (* Creation failure returns the local itself, including the bytes
     of a null pointer. Success makes its nonzero address canonical.
     The fill's status need only decode to the indicated integer. *)
  Theorem wp_witness_calls client make fill drop q cell (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_tuple_witness drop fill make) -∗
    WP Call (Val make) [Val (i2v 1 i64)] {{ build_calls (witness_call fill q cell) drop Φ }} -∗
    WP call_pair client q cell {{ Φ }}.
  Proof.
    iIntros "Hfn Hmake".
    iApply (wp_pair_local void* "value" "cell" "result" with "Hfn"); [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm". witness_jump. wps_bind.
    iApply (wp_wand with "Hmake"). iIntros (v) "[[%Hv H]|H]".
    - change (val_to_loc v = Some NULL_loc) in Hv.
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm"). iIntros (Hm) "Hm".
      wps_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st) "Hm". rewrite Hcast.
      iApply (wps_if_ptr with "[]"); [exact Hv|iApply wp_if_precond_null|].
      rewrite bool_decide_false; last by intros H; apply H. witness_jump. witness_jump.
      wps_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st') "Hm". rewrite Hcast. iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iFrame "Ha Hb H". iExists v. by iFrame.
    - iDestruct "H" as (p [Hv Hnz]) "[Htest Hfill]".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wps_if_ptr with "Htest"); first apply val_to_of_loc.
      rewrite bool_decide_true; last by intros ->. witness_jump. wps_bind.
      iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hfill"). iIntros (r) "[[%Hr H]|[%Hr H]]".
      + iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. witness_jump. witness_jump.
        wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". witness_close Ha Hb Hm.
      + iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. witness_jump. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
        iApply (wp_wand with "H"). iIntros (u) "H".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext. witness_close Ha Hb Hm.
  Qed.
End Witness.
