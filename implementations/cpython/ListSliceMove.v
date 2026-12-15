From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListSlots ListSetWrite ListRegion ListMove
  ListSliceDelta ListSliceSave ListSliceCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition move_target f l :=
  ((use{PtrOp} (Val (sv_item l))) at_offset{void*, PtrOp, IntOp i64}
    ((use{IntOp i64} (Val (sf_high f))) +{IntOp i64, IntOp i64}
      (use{IntOp i64} (Val (sv_delta l)))))%E.
Definition move_origin f l :=
  ((use{PtrOp} (Val (sv_item l))) at_offset{void*, PtrOp, IntOp i64}
    (use{IntOp i64} (Val (sf_high f))))%E.
Definition move_expr e f l (left : bool) :=
  Call (Val (sl_memmove e))
    [if left then move_target f l else move_origin f l;
     if left then move_origin f l else move_target f l;
     UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val (sv_tail l)))%E].

Section Movement.
  Context `{!refinedcG Σ}.

  Definition move_cells f l base jv :=
    (pointer_word (sv_item l) base ∗ sf_high f ↦ jv ∗ number (sv_delta l) (-1))%I.

  Lemma read_move_address f l base jv i (first : bool) :
    slice_layout f -> val_to_Z jv i64 = Some (i+1) -> 0 ≤ i ->
    region_bounds base i -∗
    reads_ptr (move_cells f l base jv) (if first then move_target f l else move_origin f l)
      (if first then base offset{void*}ₗ i else base offset{void*}ₗ (i+1)).
  Proof.
    iIntros ([_ [_ [Hj _]]] Hjv Hi) "[#Ba #Bb] !>". iIntros (Φ) "([%Ha Ha] & Hj & Hd) Hnext".
    destruct first; simpl.
    - iDestruct "Hd" as (dv [Hd Hdv]) "Hd".
      rewrite /move_target. iApply wp_left_operand. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hj Hjv with "Hj"). iIntros "Hj".
      iApply wp_right_operand.
      iApply (wp_int_local _ _ _ _ _ Hd Hdv with "Hd"). iIntros "Hd".
      have Hi' : i ∈ i64.
      { have H := val_to_Z_in_range _ _ _ Hjv. change (-2^63 ≤ i+1 ≤ 2^63-1) in H.
        change (-2^63 ≤ i ≤ 2^63-1). lia. }
      iApply (wp_int_arithop _ _ _ _ (i+1) (-1) i); [done|done| |done|].
      { change (Some (i + 1 + -1) = Some i). f_equal. lia. }
      iIntros (v Hv). iNext. iApply wp_right_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_offset with "Ba"); [apply val_to_of_loc|by eapply val_to_of_Z|]. iNext.
      iApply ("Hnext" with "[$Ha $Hj Hd]"). iSplit; first done. iExists dv. by iFrame.
    - iApply (wp_slot_at _ _ _ _ _ _ Ha Hj Hjv with "Bb Ha Hj"). iIntros "Ha Hj".
      by iApply ("Hnext" with "[$Ha $Hj $Hd]").
  Qed.

  Lemma wp_move_call e f l base jv i post left (Φ : val -> iProp Σ) :
    slice_layout f -> val_to_Z jv i64 = Some (i+1) -> 0 ≤ i ->
    region_bounds base i -∗ move_cells f l base jv -∗ number (sv_tail l) (tail_bytes post) -∗
    (∀ u, ⌜val_to_Z u u64 = Some (tail_bytes post)⌝ -∗ move_cells f l base jv -∗
      number (sv_tail l) (tail_bytes post) -∗
      WP list_move_call (sl_memmove e) base i u left {{ Φ }}) -∗
    WP move_expr e f l left {{ Φ }}.
  Proof.
    iIntros (Hlayout Hj Hi) "#B Hcells Htail Hnext".
    iPoseProof (read_move_address f l base jv i left Hlayout Hj Hi with "B") as "#Hdest".
    iPoseProof (read_move_address f l base jv i (negb left) Hlayout Hj Hi with "B") as "#Hsrc".
    rewrite /move_expr.
    replace (if left then move_origin f l else move_target f l)
      with (if negb left then move_target f l else move_origin f l) by (destruct left; done).
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hdest" with "Hcells"). iIntros "Hcells".
    iApply ("Hsrc" with "Hcells"). iIntros "Hcells".
    iDestruct "Htail" as (v [Ha Hv]) "Ha".
    iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_integer_cast _ _ _ _ _ Hv).
    { have H := val_to_Z_in_range _ _ _ Hv. change (-2^63 ≤ tail_bytes post ≤ 2^63-1) in H.
      change (0 ≤ tail_bytes post ≤ 2^64-1). unfold tail_bytes in *. lia. }
    iIntros (u Hu). destruct left; iApply ("Hnext" $! u with "[] Hcells [Ha]");
      [done|iExists v|done|iExists v]; by iFrame.
  Qed.
End Movement.
