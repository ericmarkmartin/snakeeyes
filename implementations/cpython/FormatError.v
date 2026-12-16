From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Ternary Stack Binding Raise BuildInput MessageLink.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers FormatErrorFrame.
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

  (* A null result can be the null pointer value or all zero bytes.
     Preserve the raw value across the temporary store and comparison. *)
  Lemma wps_message_test tmp v msg join yes no blocks Φ :
    val_to_loc v = Some msg ->
    wp_if_precond msg -∗ tmp ↦|void*| -∗
    (⌜has_layout_loc tmp void*⌝ -∗ tmp ↦ v -∗
      WPs (if decide (msg = NULL_loc) then no else yes) {{ blocks, Φ }}) -∗
    WPs (Val tmp <-{PtrOp} Val v;
      if{IntOp i32,join}: (use{PtrOp} (Val tmp)) !={PtrOp, PtrOp, i32} (NULL)
      then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros (Hv) "Htest Htmp H".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Htmp) "Htmp". wps_bind. wp_bind.
    iApply (wp_reference_load _ _ _ _ Htmp Hv with "Htmp"). iIntros "Htmp".
    iApply (wp_reference_test _ _ _ Hv with "Htest").
    iApply wps_if; first apply i2v_bool_Some. destruct (decide (msg = NULL_loc)) as [->|Hne].
    - rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H.
      by iApply ("H" with "[//] Htmp").
    - rewrite (bool_decide_true (msg ≠ NULL_loc)); last done.
      by iApply ("H" with "[//] Htmp").
  Qed.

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
      format_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
      iApply (wp_wand with "Hset"). iIntros (s) "Hdrop".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
      iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
      iApply (wp_cast_loc _ _ msg); first apply val_to_of_loc. iNext.
      iApply (wp_wand with "Hdrop"). iIntros (u) "Hdone".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      format_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Htmp with "Htmp") as "Htmp".
      iFrame "Ha Hb Hc Hd Htmp". iExists tt. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Body.
