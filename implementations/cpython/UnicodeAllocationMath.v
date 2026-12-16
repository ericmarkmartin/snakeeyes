From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeClass IntegerCell TruthOps.

Local Open Scope Z_scope.

(* Compact allocation and reallocation use the same signed arithmetic.
   Indirect storage excludes the header but includes the terminator. *)
Definition limit_math (header width : loc) :=
  ((((i2v 9223372036854775807 i64) -{IntOp i64, IntOp i64}
      (use{IntOp i64} (Val header))) /{IntOp i64, IntOp i64}
      (use{IntOp i64} (Val width))) -{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E.

Definition payload_math (size width : loc) :=
  (((use{IntOp i64} (Val size)) +{IntOp i64, IntOp i64}
       (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32))) ×{IntOp i64, IntOp i64}
       (use{IntOp i64} (Val width)))%E.

Definition allocation_math (size header width : loc) :=
  ((use{IntOp i64} (Val header)) +{IntOp i64, IntOp i64} payload_math size width)%E.

Section Arithmetic.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition allocation_fields header width c :=
    (integer_field header i64 (class_header c) ∗ integer_field width i64 (class_kind c))%I.

  Lemma wp_limit_math header width c Φ :
    allocation_fields header width c -∗ (∀ v, ⌜val_to_Z v i64 = Some (allocation_limit c)⌝ -∗
      allocation_fields header width c -∗ Φ v) -∗ WP limit_math header width {{ Φ }}.
  Proof.
    iIntros "[Hh Hw] Hnext". rewrite /limit_math.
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

  Lemma wp_payload_math size width n k Φ :
    (n + 1) ∈ i64 -> (n + 1) * k ∈ i64 ->
    integer_field size i64 n -∗ integer_field width i64 k -∗
    (∀ v, ⌜val_to_Z v i64 = Some ((n + 1) * k)%Z⌝ -∗
      integer_field size i64 n -∗ integer_field width i64 k -∗ Φ v) -∗
    WP payload_math size width {{ Φ }}.
  Proof.
    iIntros (Hsucc Hmul) "Hn Hw Hnext".
    rewrite /payload_math. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (s Hs) "Hn". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n + 1)); [done|done|done|done|].
    iIntros (x Hx). iNext. iApply wp_right_operand.
    iApply (wp_read_integer with "Hw"). iIntros (w Hw) "Hw".
    iApply (wp_int_arithop _ _ _ _ (n + 1) k ((n + 1) * k));
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (y Hy). iNext. iApply ("Hnext" with "[] Hn Hw"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_allocation_math size header width c n Φ :
    0 < n -> n ≤ allocation_limit c ->
    integer_field size i64 n -∗ allocation_fields header width c -∗
    (∀ v, ⌜val_to_Z v i64 = Some (allocation_size c n)⌝ -∗
      integer_field size i64 n -∗ allocation_fields header width c -∗ Φ v) -∗
    WP allocation_math size header width {{ Φ }}.
  Proof.
    iIntros (Hn Hlimit) "Hn [Hh Hw] Hnext".
    have [Hsucc [Hmul [Hadd Hcast]]] := allocation_fits c n Hn Hlimit.
    rewrite /allocation_math. iApply wp_left_operand.
    iApply (wp_read_integer with "Hh"). iIntros (h Hh) "Hh". iApply wp_right_operand.
    iApply (wp_payload_math _ _ _ _ _ Hsucc Hmul with "Hn Hw"). iIntros (y Hy) "Hn Hw".
    iApply (wp_int_arithop _ _ _ _ (class_header c) ((n + 1) * class_kind c)
      (allocation_size c n)); [done|done|done|done|].
    iIntros (z Hz). iNext. iApply ("Hnext" with "[] Hn [$Hh $Hw]"). iPureIntro. by eapply val_to_of_Z.
  Qed.
End Arithmetic.
