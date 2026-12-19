From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ReserveFields TupleArrayFrame TupleArray
  Immortal Decrement CheckCallFrame MakeTpCallFrame MakeTpCallFinish
  MakeTpCallInvoke MakeTpCallPrepare.
Require SnakeEyes.CPython.MemoryErrorCode SnakeEyes.CPython.TupleCollectCode
  SnakeEyes.CPython.ReleaseCode.

Local Open Scope Z_scope.

Section Empty.
  Context `{!refinedcG Σ}.

  Definition mt_tuple_entries e a rt dealloc test :=
    (fntbl_entry (mt_from_array e) (array_body a) ∗
     fntbl_entry (ta_empty a) (TupleCollectCode.impl_tuple_get_empty rt) ∗
     loc_in_bounds rt (ly_size MemoryErrorCode.struct_runtime) ∗
     fntbl_entry (mt_dec e) (ReleaseCode.impl_Py_DECREF dealloc test) ∗
     fntbl_entry test ReleaseCode.impl_snakeeyes_immortal_bit)%I.

  Definition mt_empty rt share := full_count (empty_tuple rt) (max_int u32) share.

  (* A zero-length call can supply a null array. No array cells or
     allocator are required. The callback may borrow the same singleton
     on nested calls, so pass the entire available share through. *)
  Lemma mt_package_empty e a rt dealloc test t p args n target share Φ :
    val_to_Z n i64 = Some 0 ->
    mt_tuple_entries e a rt dealloc test -∗ mt_empty rt share -∗
    (mt_empty rt share -∗ mt_guard e t p (empty_tuple rt) target Φ) -∗
    mt_build e t p args n target Φ.
  Proof.
    iIntros (Hn) "(#Hfn & #Hget & #Hrt & _) Hcount Hnext".
    iAssert (loc_in_bounds (empty_tuple rt) 0) as "#Hb".
    { iDestruct "Hcount" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    have Hnonnull : empty_tuple rt ≠ NULL_loc by intros Heq; rewrite Heq in Hid.
    iApply (wp__PyTuple_FromArray a _ args 1%Qp [] n _ Hn with "Hfn").
    iPoseProof (wp_tuple_get_empty with "Hget Hrt") as "Hempty".
    iApply (wp_wand with "Hempty"). iIntros (v ->).
    iExists (empty_tuple rt). iSplit; first done.
    iSplitR; first by iApply wp_if_precond_alloc.
    rewrite decide_False; last done. by iApply ("Hnext" with "Hcount").
  Qed.

  (* The singleton's saturated count makes the release a read-only
     operation. Use the verified unsigned sign-bit test. *)
  Lemma mt_release_empty e a rt dealloc test t p r share Φ :
    mt_tuple_entries e a rt dealloc test -∗ mt_empty rt share -∗
    (mt_empty rt share -∗ WP check_call (mt_check e) t p r NULL_loc {{ Φ }}) -∗
    mt_finish e t p (empty_tuple rt) r Φ.
  Proof.
    iIntros "(_ & _ & _ & Hdec & Htest) Hcount Hnext".
    iApply (wp_decrement_bit _ _ _ _ (max_int u32) share _ with
      "Hdec Htest Hcount [Hnext]"); [done|done|].
    rewrite /release_next. change (immortal (max_int u32)) with true.
    iIntros "Hcount !>". by iApply ("Hnext" with "Hcount").
  Qed.
End Empty.
