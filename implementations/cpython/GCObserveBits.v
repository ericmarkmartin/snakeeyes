From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary Stack Branch.
From SnakeEyes.CPython Require Import SequenceCheck GCLinks GCObserveCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bit_body field as_gc :=
  match field with
  | IsTracked => impl__PyObject_GC_IS_TRACKED as_gc
  | IsFinalized => impl__PyGC_FINALIZED as_gc
  end.
Definition bit_direction field := if field is IsTracked then NextLink else PreviousLink.
Definition bit_value field k :=
  let n := link_number k in
  bool_decide ((if field is IsTracked then n else Z.land n 1) ≠ 0).

Lemma observe_helpers :
  impl__Py_AS_GC = GCTrackCode.impl__Py_AS_GC /\
  struct_gc_head = GCTrackCode.struct_gc_head /\
  impl_Py_TYPE = ProtocolCode.impl_Py_TYPE.
Proof. split; first done. split; [apply struct_layout_eq|]; done. Qed.

Section Header.
  Context `{!refinedcG Σ}.

  Definition bit_cell field p k := link_cell (gc_head p) (bit_direction field) k.

  Lemma wp_word_nonzero v n (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some n ->
    Φ (i2v (bool_code (bool_decide (n ≠ 0))) i32) -∗
    WP BinOp (NeOp i32) (IntOp u64) (IntOp u64) (Val v)
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 0 i32)) {{ Φ }}.
  Proof.
    iIntros (Hv) "H". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply (wp_int_ne _ _ _ n 0); [done|done|]. iNext.
    by destruct (bool_decide (n ≠ 0)).
  Qed.

  Lemma wp_bit_read a p field k (Φ : val -> iProp Σ) :
    has_layout_loc a void* ->
    a ↦ val_of_loc (gc_head p) -∗ bit_cell field p k -∗
    (a ↦ val_of_loc (gc_head p) -∗ bit_cell field p k -∗
      Φ (i2v (bool_code (bit_value field k)) i32)) -∗
    WP BinOp (NeOp i32) (IntOp u64) (IntOp u64)
      (let v := (use{IntOp u64}
         ((use{PtrOp} (Val a)) at{struct_gc_head} (link_field (bit_direction field))))%E in
       if field is IsTracked then v else
         BinOp AndOp (IntOp u64) (IntOp u64) v (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32)))
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 0 i32)) {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha Hcell Hnext". iApply wp_left_operand.
    destruct field.
    - iApply (wp_read_link _ _ NextLink _ _ Ha with "Ha Hcell"). iIntros (v [Hv _]) "Ha Hcell".
      iApply (wp_word_nonzero _ _ _ Hv). by iApply ("Hnext" with "Ha Hcell").
    - iApply wp_left_operand.
      iApply (wp_read_link _ _ PreviousLink _ _ Ha with "Ha Hcell"). iIntros (v [Hv _]) "Ha Hcell".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
      iApply (wp_int_arithop _ _ _ _ (link_number k) 1 (Z.land (link_number k) 1)); [done|done|done|done|].
      iIntros (r Hr). iNext. iApply (wp_word_nonzero _ _ _ (val_to_of_Z _ _ _ _ Hr)).
      by iApply ("Hnext" with "Ha Hcell").
  Qed.

  Lemma wp_gc_bit field api as_gc p k :
    fntbl_entry api (bit_body field as_gc) -∗ fntbl_entry as_gc impl__Py_AS_GC -∗
    bit_cell field p k -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some (bool_code (bit_value field k))⌝ ∗
      bit_cell field p k }}.
  Proof.
    iIntros "Hfn Hhead Hcell".
    iAssert (loc_in_bounds (gc_head p) 16) as "#Hb".
    { by iDestruct "Hcell" as "[$ _]". }
    iApply (wp_one_local "op" "gc" with "Hfn"); [by destruct field|by destruct field|by destruct field|].
    iIntros (a b Ha) "Ha Hslot".
    destruct field; iApply wps_goto; try by rewrite /local_blocks lookup_fmap /=.
    all: iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind;
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"); iIntros "Ha";
      iPoseProof (wp__Py_AS_GC with "Hhead Hb") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (r ->);
      iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    all: iIntros (Hslot) "Hslot"; wps_bind;
      iApply (wp_bit_read _ _ _ _ _ Hslot with "Hslot Hcell"); iIntros "Hslot Hcell";
      iApply wps_return;
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha";
      iPoseProof (forget_pointer _ _ Hslot with "Hslot") as "Hslot";
      iFrame; iPureIntro.
    all: match goal with |- context[bool_code ?b] => by destruct b end.
  Qed.
End Header.
