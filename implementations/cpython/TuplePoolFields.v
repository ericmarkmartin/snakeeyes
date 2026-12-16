From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize.
From SnakeEyes.CPython Require Import Fields ReserveFields ReserveCells ListNewCode ListFreelist
  TupleArrayFrame TuplePoolCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition tuple_freelist interp :=
  (object_freelists interp) at{struct__Py_object_freelists}ₗ "tuples".
Definition tuple_pool_slot interp name ly j :=
  ((tuple_freelist interp) at{struct__Py_tuple_freelist}ₗ name) offset{ly}ₗ j.
Definition tuple_head interp := tuple_pool_slot interp "items" void*.
Definition tuple_count interp := tuple_pool_slot interp "numfree" (it_layout i32).
Definition tuple_slot_expr (a b : loc) name ly :=
  ((((!{PtrOp} (Val a)) at{struct__Py_object_freelists} "tuples")
    at{struct__Py_tuple_freelist} name) at_offset{ly, PtrOp, IntOp i64}
    (use{IntOp i64} (Val b)))%E.

Lemma tuple_pool_layout interp :
  tuple_freelist interp = interp +ₗ 10968 /\
  ly_size struct__Py_tuple_freelist = 240%nat /\
  offset_of (sl_members struct__Py_tuple_freelist) "items" = Some 0%nat /\
  offset_of (sl_members struct__Py_tuple_freelist) "numfree" = Some 160%nat.
Proof.
  rewrite /tuple_freelist /object_freelists /list_object_state /GetMemberLoc !shift_loc_assoc.
  vm_compute. done.
Qed.

Section Fields.
  Context `{!refinedcG Σ}.

  Lemma read_tuple_slot a b interp name ly j :
    has_layout_loc a void* ->
    is_Some (index_of (sl_members struct__Py_tuple_freelist) name) ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    loc_in_bounds (tuple_pool_slot interp name ly j) 0 -∗
    reads_ptr (a ↦ val_of_loc (object_freelists interp) ∗ number b j)
      (tuple_slot_expr a b name ly) (tuple_pool_slot interp name ly j).
  Proof.
    iIntros (Ha Hname) "#Hb #Hslot".
    iDestruct (freelist_bounds with "Hb") as "(_ & #Harray & _)".
    iPoseProof (embedded_bounds struct__Py_object_freelists struct__Py_tuple_freelist
      "tuples" (object_freelists interp) ltac:(vm_compute; done) with "Harray") as "#Ht".
    iPoseProof (read_local_member a _ struct__Py_object_freelists "tuples"
      Ha ltac:(by eexists) with "Harray") as "#Htuple".
    iPoseProof (read_embedded _ _ _ struct__Py_tuple_freelist name Hname
      with "Ht Htuple") as "#Hfield".
    iIntros "!>" (Φ) "[Ha Hj] Hnext". iDestruct "Hj" as (v [Hj Hv]) "Hj".
    rewrite /tuple_slot_expr. set index := (use{IntOp i64} (Val b))%E. wp_bind. subst index.
    iApply (wp_int_local _ _ _ _ _ Hj Hv with "Hj"). iIntros "Hj".
    set member := (((!{PtrOp} (Val a)) at{struct__Py_object_freelists} "tuples")
      at{struct__Py_tuple_freelist} name)%E.
    wp_bind. subst member. iApply ("Hfield" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Hslot"); [apply val_to_of_loc|done|]. iNext.
    iApply ("Hnext" with "[$Ha Hj]"). by iExists v; iFrame.
  Qed.

  Lemma read_tuple_next a p :
    has_layout_loc a void* -> loc_in_bounds p (ly_size struct_tupleobject) -∗
    loc_in_bounds (tuple_start p) 0 -∗
    reads_ptr (a ↦ val_of_loc p)
      (((!{PtrOp} (Val a)) at{struct_tupleobject} "ob_item") at_offset{void*, PtrOp, IntOp i32}
        (i2v 0 i32))%E (tuple_start p).
  Proof.
    iIntros (Ha) "#Hb #Hfirst".
    iPoseProof (read_local_member a p struct_tupleobject "ob_item" Ha ltac:(by eexists)
      with "Hb") as "#Harray".
    iIntros "!>" (Φ) "Ha Hnext".
    set member := ((!{PtrOp} (Val a)) at{struct_tupleobject} "ob_item")%E.
    wp_bind. subst member. iApply ("Harray" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ _ _ _ 0); [apply val_to_of_loc|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0. by iApply "Hnext".
  Qed.
End Fields.
