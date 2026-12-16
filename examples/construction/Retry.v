From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Ternary Stack StackThree Binding CheckedPointer SavedRetry.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope string_scope.

Section Retry.
  Context `{!refinedcG Σ}.

  Local Ltac retry_jump :=
    iApply wps_goto; [by rewrite /three_local_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Local Ltac retry_invoke Ha Hb :=
    wps_bind; iApply wp_call_bind; iApply @wp_value; simpl;
    iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha";
    iApply (wp_ptr_local _ _ _ Hb with "Hb"); iIntros "Hb".

  Local Ltac retry_close Ha Hb Hc :=
    iApply wps_return;
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha";
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb";
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc";
    iFrame "Ha Hb Hc Hm".

  (* The generated wrapper writes the first exception before invoking
     the same builder again. A first-call success skips the store. *)
  Lemma wp_retry_body client get make value cell dst (Φ : option val -> val -> iProp Σ) :
    fntbl_entry client (impl_client_tuple_retry get make) -∗
    saved_cell dst None -∗
    WP call_pair make value cell {{ retry_calls (call_pair make value cell) get Φ }} -∗
    WP call_three client value (val_of_loc cell) dst
      {{ v, ∃ written, saved_cell dst written ∗ Φ written v }}.
  Proof.
    iIntros "Hfn [%Hd Hd] Hcall".
    iApply (wp_three_local void* "value" "cell" "saved" "result" with "Hfn"); [done|done|done|].
    iIntros (a b c m Ha Hb Hc) "Ha Hb Hc Hm".
    retry_jump. retry_invoke Ha Hb.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iApply (wps_pointer_branch with "Hm H"). iSplit.
    - iIntros "Hm Hget". retry_jump. retry_jump. wps_bind.
      iApply (wp_wand with "Hget"). iIntros (u) "[%Hu Hretry]".
      destruct Hu as [p [Hu _]].
      wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iPoseProof (forget_pointer _ NULL_loc Hd with "Hd") as "Hd".
      iApply (wps_store _ _ _ PtrOp with "Hd"); first by apply val_to_loc_length; eauto.
      iIntros (_) "Hd". retry_invoke Ha Hb.
      iApply (wp_wand with "Hretry"). iIntros (z) "H".
      retry_close Ha Hb Hc. iExists (Some u). iFrame "H". by iFrame.
    - iIntros (p Hm) "Hm H". retry_jump. wps_bind.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm".
      retry_close Ha Hb Hc. iExists None. iFrame "H". by iFrame.
  Qed.
End Retry.
