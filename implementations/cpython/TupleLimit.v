From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps LongWord GenericBounds GCMalloc TupleCollectCode.

Local Open Scope Z_scope.

(* sizeof(PyTupleObject) includes one pointer. CPython removes that word
   when checking the largest permitted variable payload. *)
Definition tuple_limit := (max_int i64 - 24) / 8.
Definition tuple_bytes n := 24 + 8 * n.

Lemma tuple_limit_iff n :
  n ≤ tuple_limit <-> tuple_bytes n ≤ max_int i64.
Proof. unfold tuple_limit, tuple_bytes. change (n ≤ (2^63-1-24) / 8 <-> 24+8*n ≤ 2^63-1). lia. Qed.

Definition tuple_overflow (c : loc) :=
  ((UnOp (CastOp $ IntOp size_t) (IntOp u64)
      (UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} (Val c))))
    >{IntOp size_t, IntOp size_t, i32}
    (((UnOp (CastOp $ IntOp size_t) (IntOp u64)
        (UnOp (CastOp $ IntOp u64) (IntOp i64) (i2v 9223372036854775807 i64)))
      -{IntOp size_t, IntOp size_t}
      ((i2v (layout_of struct_tupleobject).(ly_size) size_t) -{IntOp size_t, IntOp size_t}
        (i2v (void*).(ly_size) size_t)))
      /{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Section Arithmetic.
  Context `{!refinedcG Σ}.

  Lemma wp_tuple_overflow c u n (Φ : val -> iProp Σ) :
    has_layout_loc c (it_layout i64) -> val_to_Z u i64 = Some n -> 0 ≤ n ->
    c ↦ u -∗ (c ↦ u -∗ Φ (i2v (bool_to_Z (bool_decide (n > tuple_limit))) i32)) -∗
    WP tuple_overflow c {{ Φ }}.
  Proof.
    iIntros (Hc Hu Hnonnegative) "Hc HΦ". rewrite /tuple_overflow.
    have Hrange : n ∈ u64.
    { have Hn := val_to_Z_in_range _ _ _ Hu. change (-2^63 ≤ n ≤ 2^63-1) in Hn.
      change (0 ≤ n ≤ 2^64-1). lia. }
    iApply wp_left_operand. iApply wp_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply (wp_integer_cast _ _ n); [done|done|].
    iIntros (t Ht). iApply (wp_integer_cast _ _ n); [done|done|].
    iIntros (v Hv). iApply wp_right_operand. iApply wp_left_operand. iApply wp_left_operand.
    iApply wp_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (max_int i64) size_t) (max_int i64)); [done|done|]. iNext.
    iApply wp_right_operand. iApply (wp_int_arithop _ _ _ _ 32 8 24); [done|done|done|done|].
    iIntros (h Hh). iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 24 (max_int i64 - 24));
      [done|by eapply val_to_of_Z|done|done|].
    iIntros (m Hm). iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64 - 24) 8 tuple_limit);
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (limit Hl). iNext.
    iApply (wp_int_gt _ _ _ n tuple_limit); [done|by eapply val_to_of_Z|].
    iNext. by iApply ("HΦ" with "Hc").
  Qed.
End Arithmetic.
