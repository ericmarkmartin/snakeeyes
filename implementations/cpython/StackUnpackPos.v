From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Ssize PointerArray.
From SnakeEyes.CPython Require Import ReserveCells ListShiftOps ArrayCopy TupleSlots StackUnpackFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Copy.
  Context `{!refinedcG Σ}.

  (* Both loops fill the next uninitialized pointer slot. Nothing
     requires the old contents to encode a pointer, even NULL. *)
  Lemma wps_su_fill Q Φ a b array n pre y s :
    (length pre < n)%nat ->
    pointer_word a array -∗ number b (length pre) -∗ inline_prefix array n pre -∗
    (pointer_word a array -∗ number b (length pre) -∗
      inline_prefix array n (pre ++ [y]) -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((!{PtrOp} (Val a)) at_offset{void*, PtrOp, IntOp i64}
       (use{IntOp i64} (Val b)) <-{PtrOp} Val y; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hlt) "[%Ha Ha] Hi Hprefix Hnext".
    iDestruct (inline_destination array n pre y ltac:(lia) with "Hprefix") as "[Hslot Hback]".
    iAssert (loc_in_bounds (array offset{void*}ₗ length pre) 0) as "#Hb".
    { iDestruct "Hslot" as (v _ _) "Hv". by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    set vy := val_of_loc y. wps_bind.
    iApply (wp_slot_address _ _ _ _ _ Ha with "Hb Ha Hi"). iIntros "Ha Hi".
    iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    iIntros "_ Hslot". by iApply ("Hnext" with "[$Ha] Hi (Hback Hslot)").
  Qed.

  (* The positional loop loads args[i] inside the argument to
     _Py_NewRef. The input array can be a read-only tuple loan. *)
  Lemma wps_su_pos_item dict e f src dst q pre xs y (R : iProp Σ) Φ :
    xs !! length pre = Some y ->
    pointer_word (su_args f) src -∗ pointer_word (su_stack f) dst -∗
    number (su_index f) (length pre) -∗ number (su_nargs f) (length xs) -∗
    pointer_array src q xs -∗ inline_prefix dst (length xs) pre -∗
    WP call_ptr (su_retain e) y {{ v, ⌜v = val_of_loc y⌝ ∗ R }} -∗
    (pointer_word (su_args f) src -∗ pointer_word (su_stack f) dst -∗
      number (su_index f) (Z.of_nat (length pre) + 1) -∗ number (su_nargs f) (length xs) -∗
      pointer_array src q xs -∗ inline_prefix dst (length xs) (pre ++ [y]) -∗
      R -∗ WPs Goto "#4" {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#5" {{ su_blocks dict e f, Φ }}.
  Proof.
    iIntros (Hidx) "[%Ha Ha] Hd Hi Hn Hsrc Hdst Hcall Hnext".
    have Hlt := lookup_lt_Some _ _ _ Hidx.
    iAssert (loc_in_bounds (src offset{void*}ₗ length pre) 0) as "#Hb".
    { iDestruct (pointer_array_cell _ _ _ _ _ Hidx with "Hsrc") as "(_ & Hcell & _)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hcell"). }
    su_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand.
    set source := ((!{PtrOp} (Val (su_args f))) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (su_index f))))%E.
    wp_bind. subst source.
    iApply (wp_slot_address _ _ _ _ _ Ha with "Hb Ha Hi"). iIntros "Ha Hi".
    iApply (wp_pointer_array_read _ _ _ _ _ _ Hidx with "Hsrc"). iIntros "Hsrc".
    iApply (wp_cast_loc _ _ y); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> HR]".
    iApply (wps_su_fill _ _ _ _ _ _ _ y _ Hlt with "Hd Hi Hdst").
    iIntros "Hd Hi Hdst". su_jump.
    iDestruct "Hi" as (iv [Hi Hiv]) "Hi".
    iDestruct "Hn" as (nv [Hn Hnv]) "Hn".
    iApply (wps_increment _ _ _ _ _ (Z.of_nat (length xs)) _ Hi Hiv ltac:(lia)
      (val_to_Z_in_range _ _ _ Hnv) with "Hi").
    iIntros (r Hr) "Hi". iApply ("Hnext" with "[$Ha] Hd [Hi] [Hn] Hsrc Hdst HR"); first done.
    - iExists r. by iFrame.
    - iExists nv. by iFrame.
  Qed.
End Copy.
