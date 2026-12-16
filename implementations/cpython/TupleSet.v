From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Stack Branch PointerArray.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck Payload
  IndexBounds IndexError ListSetError ListSet TupleArrayFrame TupleNewCode
  TupleUnique TupleSetFrame TupleSetWrite.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition tuple_bad_call e :=
  Call (Val (idx_bad_call (ts_index e)))
    [Val (idx_tuple_file (ts_index e)); Val (i2v 118 i32)].

Section Assign.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition tuple_set_entries e api :=
    (fntbl_entry api (tuple_set_body e) ∗ tuple_guard (ts_index e) (ts_refcnt e) ∗
     fntbl_entry (idx_size (ts_index e)) impl_Py_SIZE)%I.

  Definition tuple_refused e (bad : bool) q Φ :=
    (WP call_ptr (ts_xdec e) q {{ _,
       WP (if bad then tuple_bad_call e else setitem_error (ts_index e) (ts_message e))
         {{ _, Φ (i2v (-1) i32) }} }})%I.

  Lemma wps_tuple_refused e f bad q Φ :
    has_layout_loc (sf_item f) void* ->
    sf_tuple f ↦|void*| -∗ sf_index f ↦|it_layout i64| -∗ sf_item f ↦ val_of_loc q -∗
    sf_old f ↦|void*| -∗ sf_dst f ↦|void*| -∗ sf_cell f ↦|void*| -∗
    tuple_refused e bad q Φ -∗
    WPs Goto (if bad then "#8" else "#6") {{ tuple_set_blocks e f, tuple_set_post f Φ }}.
  Proof.
    iIntros (Hc) "Ha Hb Hc Hu Hd Hj Hdrop".
    destruct bad; tuple_set_jump;
      iApply (wps_drop_local _ _ _ _ _ _ _ Hc with "Hc Hdrop"); iIntros "Hc Herror";
      wps_bind; iApply (wp_wand with "Herror"); iIntros (v) "HΦ";
      iApply wps_exprs.
    all: iApply step_fupd_intro; [done|iNext].
    all: wps_bind; iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]; iNext.
    all: iApply wps_return; by iFrame.
  Qed.

  (* A failed uniqueness test needs no size or array. Out of range
     indices need the size, but no access to a slot. All calls to
     Py_XDECREF receive the fields after their last use by SetItem. *)
  Definition tuple_attempt e p t flags n (xs : list loc) i q Φ :=
    (if negb (feature flags (1 ≪ 26)) || bool_decide (n ≠ 1) then
       counted_tuple p t flags n -∗ tuple_refused e true q Φ
     else var_size p (length xs) ∗
       match at_index xs i with
       | None => counted_tuple p t flags n -∗ var_size p (length xs) -∗ tuple_refused e false q Φ
       | Some old =>
         loc_in_bounds p (ly_size struct_tupleobject) ∗ pointer_array (tuple_start p) 1 xs ∗
         (counted_tuple p t flags n -∗ var_size p (length xs) -∗
           pointer_array (tuple_start p) 1 (replace_at xs i q) -∗
           WP call_ptr (ts_xdec e) old {{ _, Φ (i2v 0 i32) }})
       end)%I.

  Theorem wp_PyTuple_SetItem e api p t flags n xs iv i q Φ :
    val_to_Z iv i64 = Some i ->
    tuple_set_entries e api -∗ counted_tuple p t flags n -∗
    tuple_attempt e p t flags n xs i q Φ -∗
    WP call_three api p iv q {{ Φ }}.
  Proof.
    iIntros (Hi) "(#Hfn & #Hguard & #Hsize) Hp Hnext".
    iApply (wp_tuple_set_frame _ _ _ _ _ _ _ Hi with "Hfn").
    iIntros (f Ha Hb Hc) "Ha Hb Hc Hu Hd Hj".
    iPoseProof (read_tuple_guard _ _ _ p t flags n Ha with "Hguard") as "#Hcheck".
    tuple_set_jump. wps_bind.
    iApply ("Hcheck" with "[$Ha $Hp]"). iIntros (v Hv) "[Ha Hp]".
    iApply wps_if; first exact Hv. rewrite /tuple_attempt.
    destruct (negb (feature flags (1 ≪ 26)) || bool_decide (n ≠ 1)).
    - iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      by iApply (wps_tuple_refused _ _ true _ _ Hc with "Ha Hb Hc Hu Hd Hj (Hnext Hp)").
    - iDestruct "Hnext" as "[Hn Hnext]". tuple_set_jump. tuple_set_jump. wps_bind.
      iPoseProof (read_Py_SIZE _ p (length xs) with "Hsize") as "#Hget".
      iPoseProof (read_bounds_with _ TuplePayload (idx_valid (ts_index e)) _ _ _ p iv i
        (Z.of_nat (length xs)) Ha Hb Hi (Nat2Z.is_nonneg _) with "Hget []") as "#Hbounds";
        first done.
      iApply ("Hbounds" with "[$Ha $Hb $Hn]"). iIntros (r Hr) "(Hb & Ha & Hn)".
      iApply wps_if; first exact Hr.
      have Hnone := at_index_none xs i.
      destruct (at_index xs i) as [old|] eqn:Hindex.
      + destruct (in_range i (Z.of_nat (length xs))); last naive_solver.
        iDestruct "Hnext" as "(#Hbound & Harray & Hnext)".
        tuple_set_jump. iApply (wps_tuple_assign _ _ _ _ _ _ _ _ _ Ha Hb Hc Hi Hindex
          with "Ha Hb Hc Hu Hd Hj Hbound Harray").
        by iApply ("Hnext" with "Hp Hn").
      + rewrite (proj1 Hnone eq_refl).
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        by iApply (wps_tuple_refused _ _ false _ _ Hc with "Ha Hb Hc Hu Hd Hj (Hnext Hp Hn)").
  Qed.
End Assign.
