From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Ternary Stack Binding Raise BuildInput MessageLink.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers FormatErrorFrame.
From SnakeEyes.CPython Require Export MessageTest.
Local Open Scope string_scope.

Section Body.
  Context `{!refinedcG Σ}.

  Definition reset e t : binding Σ unit unit :=
    projected_binding (λ _, call_ptr (format_clear e) t) (λ _, tt).
  Definition set_message e t : binding Σ (loc * loc) unit :=
    projected_binding (λ a, call_three (format_set e) t (val_of_loc a.1) a.2) (λ _, tt).
  Definition drop e : binding Σ loc unit :=
    projected_binding (call_ptr (format_decref e)) (λ _, tt).
  Definition worker e t :=
    error_path (reset e t) (set_message e t) (drop e) (cursor_call (format_make e)).

  (* Neither the class nor the message is a ghost argument here.
     The translated helper loads both actual pointers for the setter
     and releases precisely that message before returning null. *)
  Theorem wp__PyErr_FormatV e fn t :
    fntbl_entry fn (error_body e) -∗
    realizes (worker e t) (null_binding (invoke_error fn t)).
  Proof.
    iIntros "#Hfn !>" ([[h f] p] Φ) "H".
    iApply (wp_error_frame with "Hfn").
    iIntros (a b c d tmp Ha Hb Hc Hd) "Ha Hb Hc Hd Htmp". format_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (r) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[[%Hv Hdone]|H]".
    - change (val_to_loc v = Some NULL_loc) in Hv.
      iApply (wps_message_test _ _ _ _ _ _ _ _ Hv with "[] Htmp");
        first iApply wp_if_precond_null.
      iIntros (Htmp) "Htmp". rewrite decide_True; last done.
      format_jump. format_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_reference _ _ _ Htmp Hv with "Htmp") as "Htmp".
      iFrame "Ha Hb Hc Hd Htmp". iExists tt. iFrame. iPureIntro. apply val_to_of_loc.
    - iDestruct "H" as (msg [Hv Hnz]) "[Htest Hset]".
      have Hne : msg ≠ NULL_loc by intros ->.
      iApply (wps_message_test _ _ _ _ _ _ _ _ Hv with "Htest Htmp").
      iIntros (Htmp) "Htmp". rewrite decide_False; last done.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      format_jump.
      iApply (wps_set_and_drop _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Htmp with "Ha Hb Htmp Hset").
      iIntros "Ha Hb Htmp Hdone". format_jump. iApply wps_return.
      iFrame "Ha Hb Hc Hd Htmp". iExists tt. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Body.
