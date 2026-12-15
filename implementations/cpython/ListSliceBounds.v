From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload GCMalloc IndexBounds ListCells
  ListSliceCode ListSliceFrame ListSliceBody.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Bounds.
  Context `{!refinedcG Σ}.

  (* The preceding successful read guarantees that both bounds lie
     inside [0, n] and that the second one exceeds the first by one. *)
  Lemma wps_delete_clip e f l p iv jv i n Φ :
    slice_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some (i + 1) -> 0 ≤ i < n ->
    fntbl_entry (sl_size e) impl_Py_SIZE -∗ list_size_cell p n -∗ slice_args_at f p iv jv -∗
    (list_size_cell p n -∗ slice_args_at f p iv jv -∗
      WPs Goto "#3" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#1" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros ([Ha [Hb [Hc Hd]]] Hi Hj Hbounds) "#Hsize Hn (Ha & Hb & Hc & Hd) Hnext".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hlen".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlen") as "#Hcall".
    iPoseProof (read_negative_index _ _ _ Hb Hi) as "#Hnegative".
    locked_jump. wps_bind. iApply ("Hnegative" with "Hb"). iIntros (v Hv) "Hb".
    iClear "Hnegative". rewrite bool_decide_false in Hv; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. locked_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply ("Hcall" with "[$Ha $Hn]"). iIntros (u Hu) "[Ha Hn]".
    iApply (wp_int_gt _ _ _ i n); [done|done|]. iNext. rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. locked_jump. locked_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_int_lt _ _ _ (i+1) i); [done|done|]. iNext. rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. locked_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply ("Hcall" with "[$Ha $Hn]"). iIntros (r Hr) "[Ha Hn]".
    iApply (wp_int_gt _ _ _ (i+1) n); [done|done|]. iNext. rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. locked_jump.
    by iApply ("Hnext" with "Hn [$Ha $Hb $Hc $Hd]").
  Qed.
End Bounds.
