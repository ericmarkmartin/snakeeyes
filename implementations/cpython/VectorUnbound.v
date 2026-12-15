From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch VectorCount.
From SnakeEyes.CPython Require Import TruthOps VectorCount RichSlotCode VectorUnboundFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition vf_adjust f :=
  BinOp AddOp (IntOp u64) (IntOp u64)
    (BinOp SubOp (IntOp u64) (IntOp u64)
      (use{IntOp u64} (Val (vf_raw f)))%E
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32)))
    vector_offset_expr.

Section Vector.
  Context `{!refinedcG Σ}.

  Lemma wp_vf_adjust f v n (Φ : val -> iProp Σ) :
    has_layout_loc (vf_raw f) (it_layout u64) ->
    val_to_Z v u64 = Some n -> 0 < n ≤ max_int i64 ->
    vf_raw f ↦ v -∗
    (∀ r, ⌜val_to_Z r u64 = Some (method_count n false)⌝ -∗
      vf_raw f ↦|it_layout u64| -∗ Φ r) -∗
    WP vf_adjust f {{ Φ }}.
  Proof.
    iIntros (Hr Hv Hn) "Hr Hnext".
    change (0 < n ≤ 9223372036854775807) in Hn.
    rewrite /vf_adjust. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iPoseProof (forget_int _ _ _ _ Hr Hv with "Hr") as "Hr".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n - 1)); [done|done|done| |].
    { change (0 ≤ n - 1 ≤ 18446744073709551615). lia. }
    iIntros (count Hcount). iNext. iApply wp_right_operand.
    iApply wp_vector_offset. iIntros (bit Hbit).
    iApply (wp_int_arithop _ _ _ _ (n - 1) offset_bit (method_count n false));
      [by eapply val_to_of_Z|done|done| |].
    { change (0 ≤ n - 1 + 9223372036854775808 ≤ 18446744073709551615). lia. }
    iIntros (r Hraw). iNext. iApply ("Hnext" with "[] Hr"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wps_vf_return f vector t fn args v n (Φ : val -> iProp Σ) :
    vf_layout f -> val_to_Z v u64 = Some n ->
    vf_thread f ↦ val_of_loc t -∗ vf_unbound f ↦|it_layout i32| -∗
    vf_func f ↦ val_of_loc fn -∗ vf_args f ↦ val_of_loc args -∗ vf_n f ↦|it_layout i64| -∗
    vf_raw f ↦ v -∗ WP call_vector_tstate vector t fn args v {{ Φ }} -∗
    WPs Goto "#1" {{ vf_blocks vector f, vf_post f Φ }}.
  Proof.
    iIntros ((Ht & _ & Hfn & Ha & _ & Hr) Hv) "Ht Hu Hfn Ha Hn Hr Hcall".
    vector_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hfn with "Hfn"). iIntros "Hfn".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr". iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hfn with "Hfn") as "Hfn".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hr Hv with "Hr") as "Hr". by iFrame.
  Qed.

  (* For an unbound method the receiver stays in args[0]. For a bound
     one CPython skips it and advertises the old element as scratch.
     The forwarded count is proved for any positive Py_ssize_t. *)
  Theorem wp_vectorcall_unbound api vector t flag fn args count unbound n (Φ : val -> iProp Σ) :
    val_to_Z flag i32 = Some (bool_to_Z unbound) -> val_to_Z count i64 = Some n -> 0 < n ->
    fntbl_entry api (impl_vectorcall_unbound vector) -∗
    loc_in_bounds (method_vector args unbound) 0 -∗
    (∀ v, ⌜val_to_Z v u64 = Some (method_count n unbound)⌝ -∗
      WP call_vector_tstate vector t fn (method_vector args unbound) v {{ Φ }}) -∗
    WP call_unbound api t flag fn args count {{ Φ }}.
  Proof.
    iIntros (Hflag Hcount Hpos) "#Hapi #Hargs Hcall".
    have Hn : 0 < n ≤ max_int i64.
    { split; first done. exact (proj2 (val_to_Z_in_range _ _ _ Hcount)). }
    iApply (wp_vector_frame _ _ _ _ _ _ _ _ _ _ Hflag Hcount with "Hapi").
    iIntros (f Hl) "Ht Hu Hfn Ha Hn Hr". have [_ [Hu [_ [Ha [Hcount' Hr]]]]] := Hl.
    vector_jump. wps_bind. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hcount' Hcount with "Hn"). iIntros "Hn".
    iPoseProof (forget_int _ _ _ _ Hcount' Hcount with "Hn") as "Hn".
    iApply (wp_integer_cast _ _ n _ _ Hcount).
    { change (0 ≤ n ≤ 18446744073709551615). change (0 < n ≤ 9223372036854775807) in Hn. lia. }
    iIntros (v Hv).
    iApply (wps_store _ _ _ (IntOp u64) with "Hr"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (_) "Hr". wps_bind. iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hu Hflag with "Hu"). iIntros "Hu".
    iPoseProof (forget_int _ _ _ _ Hu Hflag with "Hu") as "Hu".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z unbound)); [done|done|]. iNext.
    destruct unbound.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. vector_jump.
      iApply (wps_vf_return _ _ _ _ _ _ _ _ Hl Hv with "Ht Hu Hfn Ha Hn Hr").
      by iApply "Hcall".
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. vector_jump.
      wps_bind. iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_offset _ _ args _ _ 1 with "Hargs"); [apply val_to_of_loc|done|].
      iNext. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
      iIntros (_) "Ha". wps_bind. iApply (wp_vf_adjust _ _ _ _ Hr Hv Hn with "Hr").
      iIntros (u Hu') "Hr".
      iApply (wps_store _ _ _ (IntOp u64) with "Hr"); first exact (val_to_Z_length _ _ _ Hu').
      iIntros (_) "Hr".
      iApply (wps_vf_return _ _ _ _ _ _ _ _ Hl Hu' with "Ht Hu Hfn Ha Hn Hr").
      by iApply "Hcall".
  Qed.
End Vector.
