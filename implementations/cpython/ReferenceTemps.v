From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers.

Local Open Scope string_scope.

Definition release_local (dec a : loc) :=
  Call (Val dec) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E].

Section Temporary.
  Context `{!refinedcG Σ}.

  (* Preserve the exact representation of a nullable pointer across
     the load, cast and call, including a sequence of zero bytes. *)
  Lemma wps_release_value blocks Φ (dec a : loc) v p (R : iProp Σ) s :
    val_to_loc v = Some p -> has_layout_loc a void* -> a ↦ v -∗
    WP Call (Val dec) [Val v] {{ _, R }} -∗
    (a ↦|void*| -∗ R -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (expr: release_local dec a; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hv Ha) "Ha Hdec Hnext". rewrite /release_local. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_cast_loc _ _ p); first done. iNext.
    iApply (wp_wand with "Hdec"). iIntros (r) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    by iApply ("Hnext" with "[Ha] HR"); iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.

  Lemma wps_release_local blocks Φ dec a p (R : iProp Σ) s :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    WP call_ptr dec p {{ _, R }} -∗
    (a ↦|void*| -∗ R -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (expr: release_local dec a; s) {{ blocks, Φ }}.
  Proof. apply (wps_release_value _ _ _ _ _ _ _ _ (val_to_of_loc p)). Qed.

  (* Py_CLEAR and Py_SETREF save the destination address and read its
     old value before overwriting it. The right-hand side may itself
     read the destination or run callback code. *)
  Lemma wps_save_value blocks Φ (dst old a : loc) v p s :
    val_to_loc v = Some p -> has_layout_loc a void* ->
    dst ↦|void*| -∗ old ↦|void*| -∗ a ↦ v -∗
    (⌜has_layout_loc old void*⌝ -∗ ⌜has_layout_loc dst void*⌝ -∗
      dst ↦ val_of_loc a -∗ old ↦ v -∗ a ↦ v -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (Val dst <-{PtrOp} &(Val a);
      Val old <-{PtrOp} use{PtrOp} (!{PtrOp} (Val dst));
      s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hv Ha) "Hdst Hold Ha Hnext".
    iApply (wps_store _ _ _ PtrOp with "Hdst"); first apply val_of_loc_n_length.
    iIntros (Hdst) "Hdst". wps_bind.
    wp_bind. iApply (wp_ptr_local _ _ _ Hdst with "Hdst"). iIntros "Hdst".
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hold"); first exact (val_to_loc_length v (ex_intro _ _ Hv)).
    iIntros (Hold) "Hold". by iApply ("Hnext" with "[] [] Hdst Hold Ha").
  Qed.

  Lemma wps_save_ref blocks Φ (dst old a p : loc) s :
    has_layout_loc a void* ->
    dst ↦|void*| -∗ old ↦|void*| -∗ a ↦ val_of_loc p -∗
    (⌜has_layout_loc old void*⌝ -∗ ⌜has_layout_loc dst void*⌝ -∗
      dst ↦ val_of_loc a -∗ old ↦ val_of_loc p -∗ a ↦ val_of_loc p -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (Val dst <-{PtrOp} &(Val a);
      Val old <-{PtrOp} use{PtrOp} (!{PtrOp} (Val dst));
      s) {{ blocks, Φ }}.
  Proof. apply (wps_save_value _ _ _ _ _ _ _ _ (val_to_of_loc p)). Qed.

  Lemma wps_replace_value blocks Φ (dst a : loc) old p v s :
    val_to_loc old = Some p ->
    has_layout_loc dst void* -> has_layout_loc a void* -> has_layout_val v void* ->
    dst ↦ val_of_loc a -∗ a ↦ old -∗
    (dst ↦|void*| -∗ a ↦ v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (!{PtrOp} (Val dst) <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hold Hdst Ha Hv) "Hdst Ha Hnext". wps_bind.
    iApply (wp_ptr_local _ _ _ Hdst with "Hdst"). iIntros "Hdst".
    iPoseProof (forget_pointer _ _ Hdst with "Hdst") as "Hdst".
    iPoseProof (forget_reference _ _ _ Ha Hold with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first done.
    iIntros (_) "Ha". by iApply ("Hnext" with "Hdst Ha").
  Qed.

  Lemma wps_replace_ref blocks Φ (dst a p : loc) v s :
    has_layout_loc dst void* -> has_layout_loc a void* -> has_layout_val v void* ->
    dst ↦ val_of_loc a -∗ a ↦ val_of_loc p -∗
    (dst ↦|void*| -∗ a ↦ v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (!{PtrOp} (Val dst) <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof. apply (wps_replace_value _ _ _ _ _ _ _ _ (val_to_of_loc p)). Qed.
End Temporary.
