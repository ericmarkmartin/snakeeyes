From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Ssize Stack.
From SnakeEyes.CPython Require Import ListTake.

Local Open Scope Z_scope.

Section Move.
  Context `{!refinedcG Σ}.

  Lemma wp_previous_index a i (Φ : val -> iProp Σ) :
    0 ≤ i -> number a i -∗
    (∀ v, ⌜val_to_Z v i64 = Some (i-1)⌝ -∗ number a i -∗ Φ v) -∗
    WP ((use{IntOp i64} (Val a)) -{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E {{ Φ }}.
  Proof.
    iIntros (Hi) "Ha HΦ". iDestruct "Ha" as (u [Ha Hu]) "Ha".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Ha Hu with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ i 1 (i-1)); [done|done|done| |].
    { destruct (val_to_Z_in_range _ _ _ Hu). change (i-1 ∈ ssize_t).
      split; last lia. change (-2^63 ≤ i-1). lia. }
    iIntros (r Hr). iNext. iApply ("HΦ" with "[] [Ha]").
    - iPureIntro. by eapply val_to_of_Z.
    - iExists u. by iFrame.
  Qed.

  Lemma wp_slot_address t a base i (Φ : val -> iProp Σ) :
    has_layout_loc t void* ->
    loc_in_bounds (base offset{void*}ₗ i) 0 -∗ t ↦ val_of_loc base -∗ number a i -∗
    (t ↦ val_of_loc base -∗ number a i -∗ Φ (val_of_loc (base offset{void*}ₗ i))) -∗
    WP ((use{PtrOp} (Val t)) at_offset{void*, PtrOp, IntOp i64} (use{IntOp i64} (Val a)))%E
      {{ Φ }}.
  Proof.
    iIntros (Ht) "#Hbounds Ht Ha HΦ". iDestruct "Ha" as (v [Ha Hv]) "Ha".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    iApply ("HΦ" with "Ht [Ha]"). iExists v. by iFrame.
  Qed.

  (* One descending step transfers the value to the free cell on the
     right. Its old location becomes the next writable gap. *)
  Lemma wps_move_slot Q Φ t a base i x s :
    has_layout_loc t void* -> has_layout_loc (base offset{void*}ₗ i) void* ->
    i + 1 ∈ i64 -> t ↦ val_of_loc base -∗ number a i -∗
    (base offset{void*}ₗ i) ↦ val_of_loc x -∗ (base offset{void*}ₗ (i+1)) ↦|void*| -∗
    (t ↦ val_of_loc base -∗ number a i -∗ (base offset{void*}ₗ i) ↦|void*| -∗
      (base offset{void*}ₗ (i+1)) ↦ val_of_loc x -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((!{PtrOp} (Val t)) at_offset{void*, PtrOp, IntOp i64}
      ((use{IntOp i64} (Val a)) +{IntOp i64, IntOp i64}
        (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) <-{PtrOp}
      use{PtrOp} ((!{PtrOp} (Val t)) at_offset{void*, PtrOp, IntOp i64}
        (use{IntOp i64} (Val a))); s) {{ Q, Φ }}.
  Proof.
    iIntros (Ht Hx Hinc) "Ht Ha Hx Hgap Hnext".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hx") as "#Bsrc".
    iAssert (loc_in_bounds (base offset{void*}ₗ (i+1)) 0) as "#Bdst".
    { iDestruct "Hgap" as (v _ _) "Hv". by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    wps_bind.
    set source := ((!{PtrOp} (Val t)) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val a)))%E. wp_bind. subst source.
    iApply (wp_slot_address _ _ _ _ _ Ht with "Bsrc Ht Ha"). iIntros "Ht Ha".
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    iDestruct "Ha" as (v [Ha Hv]) "Ha".
    set vx := val_of_loc x. wps_bind. iApply wp_left_operand.
    iApply (wp_append_length _ _ _ _ Ha Hv Hinc with "Ha"). iIntros (u Hu) "Ha".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_offset with "Bdst"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hgap"); first apply val_of_loc_n_length.
    iIntros "_ Hgap". iApply ("Hnext" with "Ht [Ha] Hx Hgap"). iExists v. by iFrame.
  Qed.
End Move.
