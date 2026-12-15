From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields.

Local Open Scope string_scope.

Definition release_local (dec a : loc) :=
  Call (Val dec) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E].

Section Temporary.
  Context `{!refinedcG Σ}.

  Lemma wps_release_local blocks Φ dec a p (R : iProp Σ) s :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    WP call_ptr dec p {{ _, R }} -∗
    (a ↦|void*| -∗ R -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (expr: release_local dec a; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hdec Hnext". rewrite /release_local. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hdec"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    by iApply ("Hnext" with "[Ha] HR"); iApply (forget_pointer with "Ha").
  Qed.

  (* Py_CLEAR and Py_SETREF save the destination address and read its
     old value before overwriting it. The right-hand side may itself
     read the destination or run callback code. *)
  Lemma wps_save_ref blocks Φ (dst old a p : loc) s :
    has_layout_loc a void* ->
    dst ↦|void*| -∗ old ↦|void*| -∗ a ↦ val_of_loc p -∗
    (⌜has_layout_loc old void*⌝ -∗ ⌜has_layout_loc dst void*⌝ -∗
      dst ↦ val_of_loc a -∗ old ↦ val_of_loc p -∗ a ↦ val_of_loc p -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (Val dst <-{PtrOp} &(Val a);
      Val old <-{PtrOp} use{PtrOp} (!{PtrOp} (Val dst));
      s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Hdst Hold Ha Hnext".
    iApply (wps_store _ _ _ PtrOp with "Hdst"); first apply val_of_loc_n_length.
    iIntros (Hdst) "Hdst". wps_bind.
    wp_bind. iApply (wp_ptr_local _ _ _ Hdst with "Hdst"). iIntros "Hdst".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hold"); first apply val_of_loc_n_length.
    iIntros (Hold) "Hold". by iApply ("Hnext" with "[] [] Hdst Hold Ha").
  Qed.

  Lemma wps_replace_ref blocks Φ (dst a p : loc) v s :
    has_layout_loc dst void* -> has_layout_loc a void* -> has_layout_val v void* ->
    dst ↦ val_of_loc a -∗ a ↦ val_of_loc p -∗
    (dst ↦|void*| -∗ a ↦ v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (!{PtrOp} (Val dst) <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hdst Ha Hv) "Hdst Ha Hnext". wps_bind.
    iApply (wp_ptr_local _ _ _ Hdst with "Hdst"). iIntros "Hdst".
    iPoseProof (forget_pointer _ _ Hdst with "Hdst") as "Hdst".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first done.
    iIntros (_) "Ha". by iApply ("Hnext" with "Hdst Ha").
  Qed.
End Temporary.
