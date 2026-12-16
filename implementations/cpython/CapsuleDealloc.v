From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields CapsuleCode CapsuleCheck.

Local Open Scope string_scope.

Section Dealloc.
  Context `{!refinedcG Σ}.

  Local Lemma wps_capsule_free free untrack a m p (Q : iProp Σ) :
    has_layout_loc a void* -> has_layout_loc m void* ->
    a ↦ val_of_loc p -∗ m ↦ val_of_loc p -∗
    WP call_ptr free p {{ _, Q }} -∗
    WPs Goto "#1" {{ local_blocks (impl_capsule_dealloc free untrack) "op" "capsule" a m,
                     local_post a m (λ _, Q) }}.
  Proof.
    iIntros (Ha Hm) "Ha Hm Hfree". cap_local_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hfree"). iIntros (v) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iFrame "HQ". by iApply (forget_pointer with "Hm").
  Qed.

  (* Resolve the callback only after GC untracking. Both field reads
     precede the callback, so it receives the field back and may even
     replace the function pointer. No original field value is required
     to discharge the final deletion. *)
  Definition untracked_at mode p free (Q : iProp Σ) : iProp Σ :=
    (∃ target : option addr,
      let callback := default NULL_loc (fn_loc <$> target) in
      cap_word mode p "destructor" callback ∗
      (cap_word mode p "destructor" callback -∗
       if target is Some d then
         WP call_ptr (fn_loc d) p {{ _, WP call_ptr free p {{ _, Q }} }}
       else WP call_ptr free p {{ _, Q }}))%I.

  Lemma wp_capsule_dealloc_at mode api free untrack p (Q : iProp Σ) :
    fntbl_entry api (impl_capsule_dealloc free untrack) -∗
    WP call_ptr untrack p {{ _, untracked_at mode p free Q }} -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hapi Huntrack".
    iApply (wp_one_local "op" "capsule" with "Hapi"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". cap_local_jump.
    wps_bind. iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Huntrack"). iIntros (v) "H".
    iDestruct "H" as (target) "[Hfield Hnext]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iPoseProof (read_cap_word mode m p "destructor"
      (default NULL_loc (fn_loc <$> target)) Hm ltac:(by eexists)) as "#Hread".
    iApply ("Hread" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]".
    destruct target as [d|]; simpl.
    - iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "[]");
        first by rewrite /wp_if_precond /fn_loc.
      rewrite (bool_decide_true (fn_loc d ≠ NULL_loc)); last by discriminate.
      cap_local_jump. wps_bind. iApply wp_call_bind.
      iApply ("Hread" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hnext Hfield)"). iIntros (u) "Hfree".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_capsule_free with "Ha Hm Hfree").
    - iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "[]");
        first iApply wp_if_precond_null.
      rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H.
      cap_local_jump. by iApply (wps_capsule_free with "Ha Hm (Hnext Hfield)").
  Qed.
  Definition untracked := untracked_at BorrowCapsule.

  Lemma wp_capsule_dealloc api free untrack p (Q : iProp Σ) :
    fntbl_entry api (impl_capsule_dealloc free untrack) -∗
    WP call_ptr untrack p {{ _, untracked p free Q }} -∗
    WP call_ptr api p {{ _, Q }}.
  Proof. apply (wp_capsule_dealloc_at BorrowCapsule). Qed.
End Dealloc.
