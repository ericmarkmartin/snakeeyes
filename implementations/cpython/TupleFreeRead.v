From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch PointerArray.
From SnakeEyes.CPython Require Import Fields ReserveCells ReferenceWrappers ReleaseCode
  TupleArrayFrame TupleFreeCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  (* Evaluate the slot read before giving control to a destructor.
     No liveness proof for the element is needed when it is a hole. *)
  Definition drop_element a i :=
    (UnOp (CastOp PtrOp) PtrOp (use{PtrOp}
      (((!{PtrOp} (Val a)) at{struct_tupleobject} "ob_item")
        at_offset{void*, PtrOp, IntOp i64} (use{IntOp i64} (Val i)))))%E.

  Lemma read_drop_element a i p xs (j : nat) x :
    has_layout_loc a void* -> xs !! j = Some x ->
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    reads_ptr (a ↦ val_of_loc p ∗ number i j ∗ pointer_array (tuple_start p) 1 xs)
      (drop_element a i) x.
  Proof.
    intros Ha Hx. iIntros "#Hp". iApply read_cast. iIntros "!>" (Φ) "(Ha & Hi & Hxs) Hnext".
    iAssert (loc_in_bounds (tuple_start p offset{void*}ₗ j) 0) as "#Bb".
    { iDestruct (pointer_array_cell _ _ _ _ _ Hx with "Hxs") as "(_ & Hx & _)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hx"). }
    set addr := (((!{PtrOp} (Val a)) at{struct_tupleobject} "ob_item")
      at_offset{void*, PtrOp, IntOp i64} (use{IntOp i64} (Val i)))%E.
    wp_bind. subst addr.
    iApply wp_left_operand.
    iPoseProof (read_local_member _ _ struct_tupleobject "ob_item" Ha ltac:(by eexists)
      with "Hp") as "#Hstart".
    iDestruct "Hi" as (v [Hi Hv]) "Hi".
    iApply (wp_int_local _ _ _ _ _ Hi Hv with "Hi"). iIntros "Hi".
    iApply wp_right_operand. iApply ("Hstart" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Bb"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_pointer_array_read _ _ _ _ _ _ Hx with "Hxs"). iIntros "Hxs".
    iApply ("Hnext" with "[$Ha $Hxs Hi]"). iExists v. by iFrame.
  Qed.

  Lemma wp_hole_release xdec dec :
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    WP call_ptr xdec NULL_loc {{ _, True }}.
  Proof.
    iIntros "Hfn".
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc NULL_loc) with "Hfn []").
    - iApply wp_if_precond_null.
    - rewrite decide_True; done.
  Qed.
End Drop.
