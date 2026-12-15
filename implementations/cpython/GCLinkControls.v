From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCAllocCode GCMalloc GCLinkFields.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition enabled_field state := state at{struct__gc_runtime_state}ₗ "enabled".
Definition count_expr a := ((young_expr a) at{struct_gc_generation} "count")%E.
Definition threshold_expr a := ((young_expr a) at{struct_gc_generation} "threshold")%E.
Definition enabled_expr (a : loc) :=
  ((use{PtrOp} (Val a)) at{struct__gc_runtime_state} "enabled")%E.

Definition active_expr a :=
  ((((use{IntOp i32} (count_expr a)) >{IntOp i32,IntOp i32,i32}
       (use{IntOp i32} (threshold_expr a)))
     &&{IntOp i32,IntOp i32,i32} (use{IntOp i32} (enabled_expr a)))
   &&{IntOp i32,IntOp i32,i32} (use{IntOp i32} (threshold_expr a)))%E.

Definition check_collection n threshold enabled :=
  (bool_decide (n > threshold) && bool_decide (enabled ≠ 0) && bool_decide (threshold ≠ 0))%bool.

Section Controls.
  Context `{!refinedcG Σ}.

  Definition gc_controls state n threshold enabled : iProp Σ :=
    (loc_in_bounds state (ly_size struct__gc_runtime_state) ∗
     signed_cell (young_field state "count") n ∗
     signed_cell (young_field state "threshold") threshold ∗
     signed_cell (enabled_field state) enabled)%I.

  Lemma wps_bump_count a state n s blocks Φ :
    has_layout_loc a void* -> (n + 1) ∈ i32 ->
    loc_in_bounds state (ly_size struct__gc_runtime_state) -∗
    a ↦ val_of_loc state -∗ signed_cell (young_field state "count") n -∗
    (a ↦ val_of_loc state -∗ signed_cell (young_field state "count") (n + 1) -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (count_expr a <-{IntOp i32}
          ((use{IntOp i32} (count_expr a)) +{IntOp i32,IntOp i32} (i2v 1 i32)); s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hinc) "#Hb Ha Hn Hnext".
    iPoseProof (read_young_field a state "count" Ha ltac:(by eexists) with "Hb") as "#Hread".
    wps_bind. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread Ha Hn"). iIntros (v Hv) "Ha Hn".
    iApply (wp_int_arithop _ _ _ _ n 1 (n + 1)); [done|done|done|done|].
    iIntros (r Hr). iNext.
    by iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr)
      with "Hread Ha Hn Hnext").
  Qed.

  Lemma read_enabled a state :
    has_layout_loc a void* -> loc_in_bounds state (ly_size struct__gc_runtime_state) -∗
    reads_ptr (a ↦ val_of_loc state) (enabled_expr a) (enabled_field state).
  Proof.
    intros Ha. iIntros "#Hb !>" (Φ) "Ha HΦ".
    rewrite /enabled_expr. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct__gc_runtime_state "enabled" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext. by iApply "HΦ".
  Qed.

  Lemma wp_and_left left right (Φ : val -> iProp Σ) :
    WP left {{ v, WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val v) right {{ Φ }} }} -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32 left right {{ Φ }}.
  Proof.
    iIntros "H". rewrite /LogicalAnd. wp_bind. done.
  Qed.

  Lemma wp_and_cell P e p n b (Φ : val -> iProp Σ) :
    reads_ptr P e p -∗ P -∗ signed_cell p n -∗
    (P -∗ signed_cell p n -∗ Φ (i2v (bool_to_Z (b && bool_decide (n ≠ 0))) i32)) -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32
      (Val (i2v (bool_to_Z b) i32)) (use{IntOp i32} e)%E {{ Φ }}.
  Proof.
    iIntros "#Hread HP Hcell Hnext". rewrite /LogicalAnd. destruct b.
    - iApply (wp_if_int _ _ _ _ _ 1); first done. set rd := (use{IntOp i32} e)%E. wp_bind. subst rd.
      iApply (wp_signed_cell with "Hread HP Hcell"). iIntros (v Hv) "HP Hcell".
      iApply (wp_if_int _ _ _ _ _ n); first done.
      destruct (bool_decide (n ≠ 0)); iApply @wp_value; by iApply ("Hnext" with "HP Hcell").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      by iApply ("Hnext" with "HP Hcell").
  Qed.

  (* Evaluate the first three conditions of GC_Link. In particular,
     the freshly incremented count is reread and compared strictly. *)
  Lemma wp_active a state n threshold enabled (Φ : val -> iProp Σ) :
    has_layout_loc a void* ->
    a ↦ val_of_loc state -∗ gc_controls state n threshold enabled -∗
    (a ↦ val_of_loc state -∗ gc_controls state n threshold enabled -∗
      Φ (i2v (bool_to_Z (check_collection n threshold enabled)) i32)) -∗
    WP active_expr a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha (#Hb & Hcount & Hthreshold & Henabled) Hnext".
    iPoseProof (read_young_field a state "count" Ha ltac:(by eexists) with "Hb") as "#Hread_count".
    iPoseProof (read_young_field a state "threshold" Ha ltac:(by eexists) with "Hb") as "#Hlimit".
    iPoseProof (read_enabled a state Ha with "Hb") as "#Hen".
    rewrite /active_expr. iApply wp_and_left. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread_count Ha Hcount"). iIntros (v Hv) "Ha Hcount".
    iApply wp_right_operand. iApply (wp_signed_cell with "Hlimit Ha Hthreshold").
    iIntros (u Hu) "Ha Hthreshold".
    iApply (wp_int_gt _ _ _ n threshold); [done|done|]. iNext.
    iApply (wp_and_cell with "Hen Ha Henabled"). iIntros "Ha Henabled".
    iApply (wp_and_cell with "Hlimit Ha Hthreshold"). iIntros "Ha Hthreshold".
    by iApply ("Hnext" with "Ha [$Hb $Hcount $Hthreshold $Henabled]").
  Qed.
End Controls.
