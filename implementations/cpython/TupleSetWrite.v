From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Branch Stack PointerArray.
From SnakeEyes.CPython Require Import Fields ReserveFields ListSetWrite TupleArrayFrame
  TupleNewCode TupleSetFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Write.
  Context `{!refinedcG Σ}.

  Lemma tuple_slots_replace base xs i old q :
    at_index xs i = Some old -> pointer_array base 1 xs -∗
    ⌜has_layout_loc (base offset{void*}ₗ i) void*⌝ ∗
    (base offset{void*}ₗ i) ↦ val_of_loc old ∗
    ((base offset{void*}ₗ i) ↦ val_of_loc q -∗ pointer_array base 1 (replace_at xs i q)).
  Proof.
    iIntros (Hindex) "Harray".
    have Hlookup := at_index_lookup _ _ _ Hindex.
    unfold at_index in Hindex. destruct (i <? 0)%Z eqn:Hi; first done.
    apply Z.ltb_ge in Hi.
    iDestruct (pointer_array_cell _ _ _ _ _ Hlookup with "Harray") as "(%Hl & Hold & Hback)".
    rewrite (Z2Nat.id i Hi) in Hl. iEval (rewrite (Z2Nat.id i Hi)) in "Hold Hback".
    iFrame "Hold". iSplit; first done.
    rewrite /replace_at -insert_take_drop; last exact (lookup_lt_Some _ _ _ Hlookup).
    iIntros "Hq". by iApply "Hback".
  Qed.

  (* Py_XSETREF saves the old pointer in a temporary, then installs the
     new reference before the call that could run a finalizer. *)
  Lemma wps_tuple_exchange e f slot q old Φ :
    has_layout_loc slot void* ->
    sf_tuple f ↦|void*| -∗ sf_index f ↦|it_layout i64| -∗
    ⌜has_layout_loc (sf_item f) void*⌝ -∗ sf_item f ↦ val_of_loc q -∗
    sf_old f ↦|void*| -∗ sf_dst f ↦|void*| -∗
    ⌜has_layout_loc (sf_cell f) void*⌝ -∗ sf_cell f ↦ val_of_loc slot -∗
    slot ↦ val_of_loc old -∗
    (slot ↦ val_of_loc q -∗ WP call_ptr (ts_xdec e) old {{ _, Φ (i2v 0 i32) }}) -∗
    WPs Goto "#4" {{ tuple_set_blocks e f, tuple_set_post f Φ }}.
  Proof.
    iIntros (Hslot) "Ha Hb %Hc Hc Hu Hd %Hj Hj Hold Hnext".
    tuple_set_jump. rewrite /AddrOf. wps_bind.
    iApply (wp_ptr_local _ _ _ Hj with "Hj"). iIntros "Hj".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_ptr_local _ _ _ Hslot with "Hold"). iIntros "Hold".
    iApply (wps_store _ _ _ PtrOp with "Hu"); first apply val_of_loc_n_length.
    iIntros (Hu) "Hu". wps_bind.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc". set vq := val_of_loc q. wps_bind.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iPoseProof (forget_pointer _ _ Hslot with "Hold") as "Hold".
    iApply (wps_store _ _ _ PtrOp with "Hold"); first apply val_of_loc_n_length.
    iIntros "_ Hslot". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local (sf_old f) old Hu) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Hu"). iIntros "Hu".
    iApply (wp_wand with "(Hnext Hslot)"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    tuple_set_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done. tuple_set_jump.
    iApply wps_return.
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Hu with "Hu") as "Hu".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    iPoseProof (forget_pointer _ _ Hj with "Hj") as "Hj". by iFrame.
  Qed.

  Lemma wps_tuple_assign e f p xs iv i q old Φ :
    has_layout_loc (sf_tuple f) void* -> has_layout_loc (sf_index f) (it_layout i64) ->
    has_layout_loc (sf_item f) void* -> val_to_Z iv i64 = Some i ->
    at_index xs i = Some old ->
    sf_tuple f ↦ val_of_loc p -∗ sf_index f ↦ iv -∗ sf_item f ↦ val_of_loc q -∗
    sf_old f ↦|void*| -∗ sf_dst f ↦|void*| -∗ sf_cell f ↦|void*| -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗ pointer_array (tuple_start p) 1 xs -∗
    (pointer_array (tuple_start p) 1 (replace_at xs i q) -∗
      WP call_ptr (ts_xdec e) old {{ _, Φ (i2v 0 i32) }}) -∗
    WPs Goto "#2" {{ tuple_set_blocks e f, tuple_set_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hc Hiv Hindex) "Ha Hb Hc Hu Hd Hj #Hp Harray Hnext".
    iDestruct (tuple_slots_replace _ _ _ _ q Hindex with "Harray") as "(%Hslot & Hold & Hback)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Hitem".
    tuple_set_jump. rewrite /AddrOf. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hiv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iPoseProof (read_local _ p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
      with "Hp Hcast") as "#Hstart".
    iApply ("Hstart" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Hitem"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hj"); first apply val_of_loc_n_length.
    iIntros (Hj) "Hj". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hiv with "Hb") as "Hb".
    iApply (wps_tuple_exchange _ _ _ _ _ _ Hslot with "Ha Hb [] Hc Hu Hd [] Hj Hold [Hback Hnext]");
      try done.
    iIntros "Hq". by iApply ("Hnext" with "(Hback Hq)").
  Qed.
End Write.
