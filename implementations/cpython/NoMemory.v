From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Thread NoMemoryCode NoMemoryGuard.

Local Open Scope string_scope.

Definition reserve_call e :=
  Call (Val (memory_get e)) [Val (i2v 0 i32); Val NULL_loc; Val NULL_loc].

Lemma memory_thread_body tls :
  impl__PyThreadState_GET tls = ExceptionCode.impl__PyThreadState_GET tls.
Proof. done. Qed.

Lemma report_thread_body helper get :
  impl_PyErr_NoMemory helper get = thread_forward helper get.
Proof. done. Qed.

Section Report.
  Context `{!refinedcG Σ}.
  Implicit Types P : iProp Σ.

  (* Allocation is disabled. A reserve object or the final interpreter
     singleton must supply a live exception for the pending field. *)
  Definition reserve_service e t P : iProp Σ :=
    (WP reserve_call e {{ r, ∃ err, ⌜r = val_of_loc err⌝ ∗ loc_in_bounds err 0 ∗
        WP call_pair (memory_install e) t err {{ _, P }} }})%I.

  Definition memory_service e t P : iProp Σ :=
    (∃ p mt, initialized_class e p mt ∗
      (initialized_class e p mt -∗ reserve_service e t P))%I.

  Local Ltac report_jump :=
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Lemma wp__PyErr_NoMemory e helper t P :
    memory_entries e helper -∗ memory_service e t P -∗
    WP call_ptr helper t {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ P }}.
  Proof.
    iIntros "(Hfn & Htype & Htest) Hservice".
    iDestruct "Hservice" as (p mt) "[Hclass Hservice]".
    iApply (wp_one_local "tstate" "err" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp". report_jump. wps_bind.
    iPoseProof (wp_memory_test with "Htype Htest Hclass") as "Hguard".
    iApply (wp_wand with "Hguard"). iIntros (v) "[-> Hclass]".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. report_jump. report_jump. wps_bind.
    iPoseProof ("Hservice" with "Hclass") as "Hget".
    iApply (wp_wand with "Hget"). iIntros (r) "Hresult".
    iDestruct "Hresult" as (err) "(-> & #Herr & Hinstall)".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); first apply val_of_loc_n_length.
    iIntros (Htmp) "Htmp". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
    iDestruct (loc_in_bounds_has_alloc_id with "Herr") as %[id Hid].
    have Hnz : err ≠ NULL_loc by intros ->; discriminate.
    iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
    rewrite bool_decide_true; last done.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. report_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
    iApply (wp_wand with "Hinstall"). iIntros (v) "HP".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. report_jump.
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp"). by iFrame.
  Qed.
End Report.
