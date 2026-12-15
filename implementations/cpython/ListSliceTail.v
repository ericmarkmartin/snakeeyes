From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListSlots ListSetWrite ListRegion ListMove
  ListSliceDelta ListSliceSave ListSliceCopy ListSliceMove MemMoveModel MemCopyModel ListResizeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition resize_gate e f l :=
  (if{IntOp i32, Some "#17"}:
     (Call (Val (sl_resize e))
       [@{expr} use{PtrOp} (Val (sf_self f)); reduced_length e f l])
       <{IntOp i32, IntOp i32, i32} (i2v 0 i32)
   then Goto "#18" else Goto "#19")%E.

Section Tail.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_delete_tail e f l p base pre y post cap n jv Φ :
    slice_layout f -> val_to_Z jv i64 = Some (Z.of_nat (length pre) + 1) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> tail_bytes post ≤ max_int i64 ->
    fntbl_entry (sl_size e) impl_Py_SIZE -∗ fntbl_entry (sl_memmove e) memmove_body -∗
    sf_self f ↦ val_of_loc p -∗ move_cells f l base jv -∗ sv_tail l ↦|it_layout i64| -∗
    list_size_cell p n -∗ list_slots token base (pre ++ y :: post) cap -∗
    (region_bounds base (length pre) -∗ sf_self f ↦ val_of_loc p -∗ move_cells f l base jv -∗
      number (sv_tail l) (tail_bytes post) -∗ list_size_cell p n -∗
      list_slots token base (pre ++ post) cap -∗
      WPs resize_gate e f l {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#16" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros (Hlayout Hj Hlength Hlimit) "#Hsize #Hmove Ha (Ht & Hc & Hd) Htail Hn Hslots Hnext".
    iPoseProof (deletion_bounds with "Hslots") as "#B".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hlen".
    have [Ha [_ [Hc _]]] := Hlayout.
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlen") as "#Hcall".
    rewrite length_app length_cons in Hlength.
    have Hsub : n - (Z.of_nat (length pre) + 1) = Z.of_nat (length post) by lia.
    change (Z.of_nat (length post) * 8 ≤ 2^63 - 1) in Hlimit.
    locked_jump. wps_bind. iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply wp_left_operand. iApply ("Hcall" with "[$Ha $Hn]"). iIntros (nv Hnv) "[Ha Hn]".
    iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc".
    iApply (wp_int_arithop _ _ _ _ n (Z.of_nat (length pre)+1) (Z.of_nat (length post)));
      [done|done|by rewrite -Hsub|change (-2^63 ≤ Z.of_nat (length post) ≤ 2^63 - 1); lia|].
    iIntros (diff Hdiff). iNext.
    iApply (wp_integer_cast _ _ (Z.of_nat (length post))); [by eapply val_to_of_Z| |].
    { change (0 ≤ Z.of_nat (length post) ≤ 2^64 - 1). lia. }
    iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ (Z.of_nat (length post)) 8 (tail_bytes post));
      [done|done|done|change (0 ≤ Z.of_nat (length post) * 8 ≤ 2^64 - 1); lia|].
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ (tail_bytes post));
      [by eapply val_to_of_Z|change (-2^63 ≤ Z.of_nat (length post)*8 ≤ 2^63 - 1); lia|].
    iIntros (v Hv).
    iApply (wps_store _ _ _ (IntOp i64) with "Htail"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Htail) "Htail". wps_bind.
    iApply (wp_move_call _ _ _ _ _ _ post true _ Hlayout Hj ltac:(lia)
      with "B [$Ht $Hc $Hd] [Htail]"); first by iExists v; iFrame.
    iIntros (uv Huv) "Hcells Htail".
    iPoseProof (wp_list_move_left _ _ _ pre _ post _ _ Huv with "Hmove Hslots") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r') "Hslots".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "B Ha Hcells Htail Hn Hslots").
  Qed.
End Tail.
