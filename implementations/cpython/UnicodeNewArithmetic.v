From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeNewFrame IntegerCell TruthOps.

Local Open Scope Z_scope.

Definition limit_expr f :=
  ((((i2v 9223372036854775807 i64) -{IntOp i64, IntOp i64}
      (use{IntOp i64} (Val (nu_header f)))) /{IntOp i64, IntOp i64}
      (use{IntOp i64} (Val (nu_width f)))) -{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E.

Definition allocation_expr f :=
  UnOp (CastOp (IntOp u64)) (IntOp i64)
    ((use{IntOp i64} (Val (nu_header f))) +{IntOp i64, IntOp i64}
     (((use{IntOp i64} (Val (nu_size f))) +{IntOp i64, IntOp i64}
       (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32))) ×{IntOp i64, IntOp i64}
       (use{IntOp i64} (Val (nu_width f)))))%E.

Section Arithmetic.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_limit_expr f c Φ :
    new_sizes f c -∗ (∀ v, ⌜val_to_Z v i64 = Some (allocation_limit c)⌝ -∗
      new_sizes f c -∗ Φ v) -∗ WP limit_expr f {{ Φ }}.
  Proof.
    iIntros "[Hh Hw] Hnext". rewrite /limit_expr.
    iApply wp_left_operand. iApply wp_left_operand. iApply wp_right_operand.
    iApply (wp_read_integer with "Hh"). iIntros (h Hh) "Hh".
    iApply (wp_int_arithop _ _ _ _ (max_int i64) (class_header c)
      (max_int i64 - class_header c)); [done|done|done|by destruct c|].
    iIntros (v Hv). iNext. iApply wp_right_operand.
    iApply (wp_read_integer with "Hw"). iIntros (w Hw) "Hw".
    iApply (wp_int_arithop _ _ _ _ (max_int i64 - class_header c) (class_kind c)
      (Z.quot (max_int i64 - class_header c) (class_kind c)));
      [by eapply val_to_of_Z|done|done|by destruct c|].
    iIntros (u Hu). iNext. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (Z.quot (max_int i64 - class_header c) (class_kind c))
      1 (allocation_limit c)); [by eapply val_to_of_Z|done|done|by destruct c|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] [$Hh $Hw]").
    iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_allocation_expr f c n Φ :
    0 < n -> n ≤ allocation_limit c ->
    integer_field (nu_size f) i64 n -∗ new_sizes f c -∗
    (∀ v, ⌜val_to_Z v u64 = Some (allocation_size c n)⌝ -∗
      integer_field (nu_size f) i64 n -∗ new_lengths f -∗ Φ v) -∗
    WP allocation_expr f {{ Φ }}.
  Proof.
    iIntros (Hn Hlimit) "Hn [Hh Hw] Hnext".
    have [Hsucc [Hmul [Hadd Hcast]]] := allocation_fits c n Hn Hlimit.
    rewrite /allocation_expr. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hh"). iIntros (h Hh) "Hh".
    iApply wp_right_operand. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (s Hs) "Hn". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n + 1)); [done|done|done|done|].
    iIntros (x Hx). iNext. iApply wp_right_operand.
    iApply (wp_read_integer with "Hw"). iIntros (w Hw) "Hw".
    iApply (wp_int_arithop _ _ _ _ (n + 1) (class_kind c) ((n + 1) * class_kind c));
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (y Hy). iNext.
    iApply (wp_int_arithop _ _ _ _ (class_header c) ((n + 1) * class_kind c)
      (allocation_size c n)); [done|by eapply val_to_of_Z|done|done|].
    iIntros (z Hz). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hz) Hcast).
    iIntros (v Hv). iApply ("Hnext" with "[] Hn [Hh Hw]"); first done.
    by iApply (forget_sizes f c with "[$Hh $Hw]").
  Qed.
End Arithmetic.
