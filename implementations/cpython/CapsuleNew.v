From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ternary Stack StackThree Branch.
From SnakeEyes.CPython Require Import Fields Probe BufferMethods CapsuleCode CapsuleCheck CapsuleInit.

Local Open Scope string_scope.

Definition cap_new e msg alloc :=
  impl_PyCapsule_New (cap_base e) (cap_value_error e) msg (cap_set_error e) alloc.

Local Ltac cap_new_jump :=
  iApply wps_goto; [by rewrite /three_local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section New.
  Context `{!refinedcG Σ}.
  Implicit Types (R : loc -> iProp Σ) (F : iProp Σ).

  Definition cap_new_result payload name destructor R F (v : val) : iProp Σ :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ F) ∨ ∃ p,
      ⌜v = val_of_loc p⌝ ∗ capsule_fields p payload name destructor ∗ R p)%I.

  (* Accept any valid non-null payload, independently of whether the
     name and destructor are NULL. A failed allocation performs no
     field writes and passes its exception back to the caller. *)
  Theorem wp_PyCapsule_New e api msg alloc payload name destructor R F :
    fntbl_entry api (cap_new e msg alloc) -∗ loc_in_bounds payload 0 -∗
    WP call_ptr alloc (cap_base e) {{ v,
      (⌜v = val_of_loc NULL_loc⌝ ∗ F) ∨ ∃ p, ⌜v = val_of_loc p⌝ ∗ capsule_blank p ∗ R p }} -∗
    WP call_three api payload (val_of_loc name) destructor {{ cap_new_result payload name destructor R F }}.
  Proof.
    iIntros "Hapi #Hp Halloc".
    iApply (wp_three_local void* "pointer" "name" "destructor" "capsule" with "Hapi");
      [done|done|done|].
    iIntros (a b c m Ha Hb Hc) "Ha Hb Hc Hm". cap_new_jump. wps_bind.
    iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[id Hid].
    iPoseProof (read_is_null a payload Ha with "[]") as "#Hnull".
    { iModIntro. by iApply wp_if_precond_alloc. }
    iApply ("Hnull" with "Ha"). iIntros (v Hv) "Ha".
    rewrite bool_decide_false in Hv; last by intros ->.
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). cap_new_jump. cap_new_jump.
    wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply @wp_value. iApply (wp_wand with "Halloc").
    iIntros (r) "[[-> HF]|Hblock]".
    - iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (NULL_loc = NULL_loc) eq_refl). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      cap_new_jump. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
      iSplitL "Hm"; first by iApply (forget_pointer with "Hm"). iLeft. by iFrame.
    - iDestruct "Hblock" as (p) "(-> & Hblank & HR)".
      iAssert (loc_in_bounds p 0) as "#Hbound".
      { iDestruct "Hblank" as "[#Hbnd _]". iApply (loc_in_bounds_shorten with "Hbnd"). lia. }
      iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      cap_new_jump. cap_new_jump.
      iApply (wps_capsule_init _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hm with "Ha Hb Hc Hm Hblank").
      iIntros "$ $ $ $ Hfields". iRight. iExists p. by iFrame.
  Qed.

  (* A null payload reports ValueError before requesting storage. *)
  Theorem wp_PyCapsule_New_null e api msg alloc name destructor F :
    fntbl_entry api (cap_new e msg alloc) -∗
    WP Call (Val (cap_set_error e))
      [(use{PtrOp} (Val (cap_value_error e)))%E; Val msg] {{ _, F }} -∗
    WP call_three api NULL_loc (val_of_loc name) destructor {{ v,
      ⌜v = val_of_loc NULL_loc⌝ ∗ F }}.
  Proof.
    iIntros "Hapi Herror".
    iApply (wp_three_local void* "pointer" "name" "destructor" "capsule" with "Hapi");
      [done|done|done|].
    iIntros (a b c m Ha Hb Hc) "Ha Hb Hc Hm". cap_new_jump. wps_bind.
    iPoseProof (read_is_null a NULL_loc Ha with "[]") as "#Hnull".
    { iModIntro. iApply wp_if_precond_null. }
    iApply ("Hnull" with "Ha"). iIntros (v Hv) "Ha".
    rewrite bool_decide_true // in Hv.
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). cap_new_jump.
    wps_bind. iApply (wp_wand with "Herror"). iIntros (r) "HF".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hc"; first by iApply (forget_pointer with "Hc"). by iFrame.
  Qed.
End New.
