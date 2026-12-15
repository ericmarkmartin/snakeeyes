From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Thread ReferenceCode ReferenceWrappers
  Increment GCInterpreter GCTrackFrame MemoryErrorCode NoMemoryGuard NoMemory
  ReserveFields ReserveState ReserveCells ReserveFrame.

Local Open Scope string_scope.

Section Singleton.
  Context `{!refinedcG Σ}.

  (* The reserve is empty. This path never tries BaseException_new,
     resets a reference count, or touches a GC list. *)
  Theorem wp_reserve_empty e c d t interp inc n :
    reserve_entries e c d -∗
    fntbl_entry (reserve_retain d) (impl__Py_NewRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    reserve_thread c t interp -∗ pointer_word (reserve_head (exception_state interp)) NULL_loc -∗
    low_count (last_resort interp) n -∗
    WP reserve_call e {{ r,
      ⌜r = val_of_loc (last_resort interp)⌝ ∗ reserve_thread c t interp ∗
      pointer_word (reserve_head (exception_state interp)) NULL_loc ∗
      low_count (last_resort interp) (incremented n) }}.
  Proof.
    iIntros "#Hentries Hnew Hinc Hthread Hempty Hcount".
    iApply (wp_reserve_head with "Hentries Hthread Hempty []"); first iApply wp_if_precond_null.
    iIntros (f) "Hargs [%Hx Hx] Hi Hs Hthread Hempty".
    rewrite /reserve_branch decide_True; last done.
    reserve_jump. reserve_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
    rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. reserve_jump. reserve_jump.
    iDestruct "Hargs" as "(%Ha & Ha & Hargs & Hkwds)". wps_bind. iApply wp_right_operand.
    iApply (wp_int_local _ i32 (i2v 0 i32) 0 _ Ha ltac:(done) with "Ha"). iIntros "Ha".
    iApply (wp_int_eq _ _ _ 0 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. reserve_jump.
    remember struct__is as sl. wps_bind.
    iDestruct "Hentries" as "(_ & _ & Hget & Htls)".
    iDestruct "Hthread" as "(#Hb & Hthread & Hfield)".
    iPoseProof (wp__PyInterpreterState_GET with "Hget Htls Hthread Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hthread & Hfield)".
    iApply (wps_store _ _ _ PtrOp with "Hi"); first apply val_of_loc_n_length.
    iIntros (Hi) "Hi". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. subst sl.
    iPoseProof (read_last_resort _ _ Hi with "Hb") as "#Hlast".
    iPoseProof (read_cast with "Hlast") as "#Harg".
    iApply ("Harg" with "Hi"). iIntros "Hi".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc (last_resort interp)) with "Hnew").
    iPoseProof (wp_Py_INCREF with "Hinc Hcount") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hcount". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    iPoseProof (forget_pointer _ _ Hi with "Hi") as "Hi".
    iPoseProof (forget_word with "Hs") as "Hs".
    iFrame "Hx Hi Hs Hempty Hcount".
    iSplitL "Ha Hargs Hkwds"; first by iFrame. iSplit; first done. by iFrame "Hb ∗".
  Qed.
End Singleton.
