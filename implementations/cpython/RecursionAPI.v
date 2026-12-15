From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Recursion.
From SnakeEyes.Iris Require Import Contract Recursion.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward CString Recursion.
From SnakeEyes.CPython Require Import Thread ExceptionCode RecursionCode RecursionBudget
  RecursionOverflow RecursionEnter RecursionState.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ, !ghost_mapG Σ Z unit} {W E : Type}.
  Variable γ : gname.
  Variable tls t : loc.
  Variable base : Z -> nat -> W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable e : recursion_symbols.
  Variable get : loc.
  Local Notation state := (recursion_state γ tls t base).
  Local Notation token := (recursion_permit γ).

  Lemma wp__Py_EnterRecursiveCall api :
    fntbl_entry api (impl__Py_EnterRecursiveCall get (recursion_enter_t e)) -∗
    thread_get state get t -∗ thread_enter γ tls t base overflow e -∗
    enter_api state overflow token api.
  Proof.
    iIntros "#Hapi #Hget #Henter !>" ([p q] bytes s Hloc) "Hp Hs".
    iApply (wp_one_local "where" "tstate" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". rewrite /local_blocks /local_post.
    recursion_jump. iApply (wps_get_thread with "Hget Hs Hb").
    iIntros (Hb) "Hb Hs". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "(Henter [] Hp Hs)"); first done.
    iIntros (v) "H". iApply wps_return. by iFrame.
  Qed.

  Lemma wp__Py_LeaveRecursiveCall api :
    fntbl_entry api (impl__Py_LeaveRecursiveCall get (recursion_leave_t e)) -∗
    thread_get state get t -∗ thread_leave γ tls t base e -∗
    leave_api state token api.
  Proof.
    iIntros "#Hapi #Hget #Hleave !>" (s err) "Hpermit Hs".
    iApply (wp_thread_frame with "Hapi"); [done|done|done|].
    iIntros (a) "Ha". rewrite /thread_blocks.
    recursion_jump. iApply (wps_get_thread with "Hget Hs Ha").
    iIntros (Ha) "Ha Hs". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "(Hleave Hpermit Hs)"). iIntros (v) "Hs".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    iApply wps_return. by iFrame.
  Qed.

  Definition enter_code api local : iProp Σ :=
    (fntbl_entry api (impl_Py_EnterRecursiveCall local) ∗
     fntbl_entry local (impl__Py_EnterRecursiveCall get (recursion_enter_t e)) ∗
     fntbl_entry get (impl__PyThreadState_GET tls) ∗ recursion_entries e)%I.

  Definition leave_code api local : iProp Σ :=
    (fntbl_entry api (impl_Py_LeaveRecursiveCall local) ∗
     fntbl_entry local (impl__Py_LeaveRecursiveCall get (recursion_leave_t e)) ∗
     fntbl_entry get (impl__PyThreadState_GET tls) ∗
     fntbl_entry (recursion_leave_t e) impl__Py_LeaveRecursiveCallTstate)%I.

  Theorem wp_Py_EnterRecursiveCall api local :
    enter_code api local -∗ overflow_report tls t base overflow e -∗
    enter_api state overflow token api.
  Proof.
    iIntros "(#Hapi & Hlocal & Hget & Hentries) Hreport".
    iPoseProof (wp__PyThreadState_GET state _ _ _ with "Hget []") as "Hget";
      first iApply recursion_thread.
    iPoseProof (wp_thread_enter γ tls t base overflow e with "Hentries Hreport") as "Henter".
    iPoseProof (wp__Py_EnterRecursiveCall with "Hlocal Hget Henter") as "#H".
    iIntros "!>" ([p q] bytes s Hloc) "Hp Hs".
    iApply (wp_forward [("where", PtrOp)] api local [val_of_loc p] with "Hapi");
      [check_forwarder|check_arguments|].
    by iApply ("H" $! (p,q) bytes s with "[] Hp Hs").
  Qed.

  Theorem wp_Py_LeaveRecursiveCall api local :
    leave_code api local -∗ leave_api state token api.
  Proof.
    iIntros "(#Hapi & Hlocal & Hget & Hentry)".
    iPoseProof (wp__PyThreadState_GET state _ _ _ with "Hget []") as "Hget";
      first iApply recursion_thread.
    iPoseProof (wp_thread_leave γ tls t base e with "Hentry") as "Hleave".
    iPoseProof (wp__Py_LeaveRecursiveCall with "Hlocal Hget Hleave") as "#H".
    iIntros "!>" (s err) "Hpermit Hs".
    iApply (wp_forward_void [] api local [] with "Hapi"); [check_forwarder|check_arguments|].
    by iApply ("H" with "Hpermit Hs").
  Qed.
End API.
