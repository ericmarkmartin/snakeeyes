From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields GCLinkFields RecursionCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma recursion_layout :
  ly_size struct__ts = 312%nat /\
  offset_of (sl_members struct__ts) "c_recursion_remaining" = Some 52%nat /\
  offset_of (sl_members struct__ts) "recursion_headroom" = Some 56%nat /\
  offset_of (sl_members struct__ts) "current_exception" = Some 112%nat.
Proof. done. Qed.

Definition recursion_field (a : loc) name :=
  ((use{PtrOp} (Val a)) at{struct__ts} name)%E.
Definition remaining_address t := t at{struct__ts}ₗ "c_recursion_remaining".
Definition headroom_address t := t at{struct__ts}ₗ "recursion_headroom".

Ltac recursion_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Budget.
  Context `{!refinedcG Σ}.

  Definition recursion_cells t n h : iProp Σ :=
    (loc_in_bounds t (ly_size struct__ts) ∗
     signed_cell (remaining_address t) n ∗ signed_cell (headroom_address t) h)%I.

  Lemma read_recursion_field a t name :
    has_layout_loc a void* -> is_Some (index_of (sl_members struct__ts) name) ->
    loc_in_bounds t (ly_size struct__ts) -∗
    reads_ptr (a ↦ val_of_loc t) (recursion_field a name) (t at{struct__ts}ₗ name).
  Proof.
    intros Ha Hname. iIntros "#Hb !>" (Φ) "Ha HΦ".
    rewrite /recursion_field. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct__ts name with "Hb"); [apply val_to_of_loc|done|].
    iNext. by iApply "HΦ".
  Qed.

  Lemma wps_adjust_signed P e p n op m s blocks Φ :
    int_arithop_result i32 n 1 op = Some m ->
    int_arithop_sidecond i32 n 1 m op ->
    reads_ptr P e p -∗ P -∗ signed_cell p n -∗
    (P -∗ signed_cell p m -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e <-{IntOp i32} BinOp op (IntOp i32) (IntOp i32)
      (use{IntOp i32} e) (i2v 1 i32); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hop Hbound) "#Hread HP Hn Hnext".
    wps_bind. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread HP Hn"). iIntros (v Hv) "HP Hn".
    iApply (wp_int_arithop _ _ _ _ n 1 m); [done|done|done|done|].
    iIntros (r Hr). iNext.
    by iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr)
      with "Hread HP Hn Hnext").
  Qed.

  (* The result tests the old value. In particular 0 succeeds, storing -1. *)
  Lemma wp__Py_MakeRecCheck api t n h :
    n - 1 ∈ i32 ->
    fntbl_entry api impl__Py_MakeRecCheck -∗ recursion_cells t n h -∗
    WP call_ptr api t {{ v,
      ⌜val_to_Z v i32 = Some (bool_to_Z (bool_decide (n < 0)))⌝ ∗ recursion_cells t (n - 1) h }}.
  Proof.
    iIntros (Hdec) "Hapi (#Hb & Hleft & Hroom)".
    iApply (wp_one_local_layout (it_layout i32) "tstate" "old_remaining" with "Hapi");
      [done|done|done|].
    iIntros (a m Ha) "Ha Hm". rewrite /local_blocks /frame_post.
    iPoseProof (read_recursion_field a t "c_recursion_remaining" Ha ltac:(by eexists)
      with "Hb") as "#Hread".
    recursion_jump. wps_bind.
    iApply (wp_signed_cell with "Hread Ha Hleft"). iIntros (v Hv) "Ha Hleft".
    iApply (wps_store _ _ _ (IntOp i32) with "Hm"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iApply (wp_int_arithop _ _ _ _ n 1 (n - 1)); [done|done|done|done|].
    iIntros (r Hr). iNext.
    iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr)
      with "Hread Ha Hleft"). iIntros "Ha Hleft".
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext. iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iFrame "Ha Hm Hb Hleft Hroom". by rewrite i2v_bool_Some.
  Qed.

  Lemma wp__Py_LeaveRecursiveCallTstate api t n h :
    n + 1 ∈ i32 ->
    fntbl_entry api impl__Py_LeaveRecursiveCallTstate -∗ recursion_cells t n h -∗
    WP call_ptr api t {{ _, recursion_cells t (n + 1) h }}.
  Proof.
    iIntros (Hinc) "Hapi (#Hb & Hleft & Hroom)".
    iApply (wp_pointer_blocks "tstate" with "Hapi"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iPoseProof (read_recursion_field a t "c_recursion_remaining" Ha ltac:(by eexists)
      with "Hb") as "#Hread".
    recursion_jump.
    iApply (wps_adjust_signed _ _ _ n AddOp (n + 1) with "Hread Ha Hleft"); [done|done|].
    iIntros "Ha Hleft". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iFrame "Ha Hb Hleft Hroom".
  Qed.
End Budget.
