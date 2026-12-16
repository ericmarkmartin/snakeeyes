From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ternary Stack.
From SnakeEyes.CPython Require Import ReferenceWrappers.

Section Message.
  Context `{!refinedcG Σ}.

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

  (* _PyErr_FormatV and _PyErr_SetString share this non-null block.
     Pass the original class and message to _PyErr_SetObject, then
     release that same temporary with the new exception still active. *)
  Lemma wps_set_and_drop set drop t h msg a b tmp s blocks Φ (P : iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* -> has_layout_loc tmp void* ->
    a ↦ val_of_loc t -∗ b ↦ val_of_loc h -∗ tmp ↦ val_of_loc msg -∗
    WP call_three set t (val_of_loc h) msg {{ _, WP call_ptr drop msg {{ _, P }} }} -∗
    (a ↦|void*| -∗ b ↦|void*| -∗ tmp ↦|void*| -∗ P -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (expr: Call (Val set) [@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b); use{PtrOp} (Val tmp)];
      expr: Call (Val drop) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val tmp))];
      s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Htmp) "Ha Hb Htmp Hset Hnext".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
    iApply (wp_wand with "Hset"). iIntros (r) "Hdrop".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
    iApply (wp_cast_loc _ _ msg); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdrop"). iIntros (u) "HP".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Htmp with "Htmp") as "Htmp".
    by iApply ("Hnext" with "Ha Hb Htmp HP").
  Qed.
End Message.
