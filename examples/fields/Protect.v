From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.Examples.Fields Require Import Code.

Section Protect.
  Context `{!refinedcG Σ}.

  (* Both clients keep a nullable result in a stack slot across a
     second call. Preserve its encoding through the store and load. *)
  Lemma wps_saved_value a r (p : loc) v mid (last : loc) blocks (Q : iProp Σ) :
    has_layout_loc a void* -> is_Some (val_to_loc v) ->
    r ↦|void*| -∗
    WP mid {{ _, a ↦ val_of_loc p ∗ WP Call (Val last) [Val v] {{ _, Q }} }} -∗
    WPs (Val r <-{PtrOp} Val v; expr: mid;
      expr: Call (Val last) [@{expr} use{PtrOp} (Val r)]; Return VOID)
      {{ blocks, local_post a r (λ _, Q) }}.
  Proof.
    iIntros (Ha [h Hv]) "Hr Hmid".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hr"). iIntros (Hr) "Hr".
    wps_bind. iApply (wp_wand with "Hmid"). iIntros (u) "[Ha Hlast]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|exact Hr|exact Hwidth|].
    iNext. iIntros (st) "Hr". rewrite Hcast.
    iApply (wp_wand with "Hlast"). iIntros (k) "HQ".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    rewrite /local_post. iFrame "HQ". iSplitL "Ha".
    - by iApply (forget_pointer _ _ Ha with "Ha").
    - iExists v. by iFrame.
  Qed.

  Lemma wp_client_protected_clear_body client take clear put p (Q : iProp Σ) :
    fntbl_entry client (impl_client_protected_clear take put clear) -∗
    WP Call (Val take) [] {{ v, ⌜is_Some (val_to_loc v)⌝ ∗
      WP call_ptr clear p {{ _, WP Call (Val put) [Val v] {{ _, Q }} }} }} -∗
    WP call_ptr client p {{ _, Q }}.
  Proof.
    iIntros "Hfn Htake". iApply (wp_one_local "receiver" "saved" with "Hfn"); [done|done|done|].
    iIntros (a r Ha) "Ha Hr". iApply wps_goto.
    { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Htake"). iIntros (v) "[%Hv Hclear]".
    iApply (wps_saved_value _ _ p _ _ _ _ _ Ha Hv with "Hr").
    iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "Hclear"). by iIntros (_) "$".
  Qed.
End Protect.
