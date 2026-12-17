From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.

Local Open Scope Z_scope.

(* Shared by the read-only comparison, copy and fill models. *)
Definition byte_at (p i : expr) :=
  ((use{PtrOp} p) at_offset{it_layout u8,PtrOp,IntOp u64} (use{IntOp u64} i))%E.
Definition byte_address p i := p offset{it_layout u8}ₗ i.

Ltac copy_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Lemma byte_address_step p i : byte_address p (i + 1) = byte_address p i +ₗ 1.
Proof. rewrite /byte_address !offset_loc_sz1; [by rewrite shift_loc_assoc|done|done]. Qed.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wp_byte_at a k p iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    loc_in_bounds (byte_address p i) 0 -∗
    a ↦ val_of_loc p -∗ k ↦ iv -∗
    (a ↦ val_of_loc p -∗ k ↦ iv -∗ Φ (val_of_loc (byte_address p i))) -∗
    WP byte_at (Val a) (Val k) {{ Φ }}.
  Proof.
    iIntros (Ha Hk Hv) "#Hbounds Ha Hk Hnext".
    rewrite /byte_at. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    by iApply ("Hnext" with "Ha Hk").
  Qed.

  Lemma wps_byte_bounds l k nv n iv i yes no Q Φ :
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    l ↦ nv -∗ k ↦ iv -∗
    (l ↦ nv -∗ k ↦ iv -∗ WPs (if bool_decide (i < n) then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, None}: (use{IntOp u64} (Val k)) <{IntOp u64,IntOp u64,i32}
      (use{IntOp u64} (Val l)) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hl Hk Hn Hi) "Hl Hk Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"). iIntros "Hk".
    iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hl Hn with "Hl"). iIntros "Hl".
    iApply (wp_int_lt _ _ _ i n); [done|done|]. iNext.
    destruct (bool_decide (i < n)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Hl Hk").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Hl Hk").
  Qed.

  Lemma wps_copy_increment blocks k iv i s Φ :
    has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i -> i + 1 ∈ u64 ->
    k ↦ iv -∗ (∀ v, ⌜val_to_Z v u64 = Some (i + 1)%Z⌝ -∗ k ↦ v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val k <-{IntOp u64} (use{IntOp u64} (Val k)) +{IntOp u64,IntOp u64} (i2v 1 u64); s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Hk Hi Hinc) "Hk Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"). iIntros "Hk".
    iApply (wp_int_arithop _ _ _ _ i 1 (i + 1)); [done|done|done|done|].
    iIntros (r Hr). iNext. have Hval := val_to_of_Z _ _ _ _ Hr.
    iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
    iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first exact (val_to_Z_length _ _ _ Hval).
    iIntros (_) "Hk". by iApply ("Hnext" with "[] Hk").
  Qed.
End Loop.
