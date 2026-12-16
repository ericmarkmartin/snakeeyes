From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell GCMalloc UnicodeUnit UnicodeJoinProbe.

Local Open Scope Z_scope.

(* Indirect buffers exclude the header. They always include the
   zero unit, even when no UTF-8 cache aliases the data buffer. *)
Definition uin_sizeof width n := (n + 1) * unit_kind width.
Definition uin_limit width := Z.quot (max_int i64) (unit_kind width) - 1.

Lemma uin_limit_exact width n :
  n ≤ uin_limit width ↔ uin_sizeof width n ≤ max_int i64.
Proof.
  rewrite /uin_limit /uin_sizeof.
  change (max_int i64) with 9223372036854775807.
  destruct width; cbn [unit_kind];
    match goal with |- context [Z.quot ?a ?b] =>
      let n := eval vm_compute in (Z.quot a b) in change (Z.quot a b) with n end; lia.
Qed.

Lemma uin_fits width n :
  0 < n -> n ≤ uin_limit width ->
  (n + 1) ∈ i64 ∧ uin_sizeof width n ∈ i64 ∧ uin_sizeof width n ∈ size_t.
Proof.
  intros Hn Hlimit. apply uin_limit_exact in Hlimit.
  change (max_int i64) with 9223372036854775807 in Hlimit.
  change (-9223372036854775808 ≤ n + 1 ≤ 9223372036854775807 ∧
    -9223372036854775808 ≤ uin_sizeof width n ≤ 9223372036854775807 ∧
    0 ≤ uin_sizeof width n ≤ 18446744073709551615).
  rewrite /uin_sizeof in Hlimit |- *. destruct width; cbn [unit_kind] in *; lia.
Qed.

(* The second guard uses sizeof(wchar_t), independently of kind.
   The interval below concerns arithmetic only and says nothing
   about whether such a large allocation can succeed. *)
Lemma uin_late_check width n :
  n ≤ uin_limit width -> n > uin_limit LongWidth -> unit_kind width < 4.
Proof. destruct width; cbn [unit_kind]; lia. Qed.

Definition uin_compare (size : loc) width :=
  ((use{IntOp i64} (Val size)) >{IntOp i64, IntOp i64, i32}
   (((i2v 9223372036854775807 i64) /{IntOp i64, IntOp i64} width) -{IntOp i64, IntOp i64}
     (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32))))%E.

Definition uin_wchar :=
  (UnOp (CastOp (IntOp i64)) (IntOp size_t) (i2v (ly_size (it_layout i32)) size_t))%E.

Section Math.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma uin_local_width k width :
    ⊢ uj_value (integer_field k i64 (unit_kind width))
      (use{IntOp i64} (Val k))%E i64 (unit_kind width).
  Proof. iIntros "!>" (Φ) "Hk Hnext". by iApply (wp_read_integer with "Hk Hnext"). Qed.

  Lemma uin_wchar_width :
    ⊢ uj_value emp uin_wchar i64 (unit_kind LongWidth).
  Proof.
    iIntros "!>" (Φ) "_ Hnext". iApply (wp_cast_int _ _ (i2v 4 i64) 4); [done|done|].
    iNext. by iApply "Hnext".
  Qed.

  Lemma wp_uin_compare size width n expr P Φ :
    uj_value P expr i64 (unit_kind width) -∗ integer_field size i64 n -∗ P -∗
    (integer_field size i64 n -∗ P -∗ Φ (i2v (bool_to_Z (bool_decide (n > uin_limit width))) i32)) -∗
    WP uin_compare size expr {{ Φ }}.
  Proof.
    iIntros "#Hread Hn HP Hnext". rewrite /uin_compare.
    iApply wp_left_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply wp_left_operand. iApply wp_right_operand.
    iApply ("Hread" with "HP"). iIntros (w Hw) "HP".
    iApply (wp_int_arithop _ _ _ _ (max_int i64) (unit_kind width)
      (Z.quot (max_int i64) (unit_kind width))); [done|done|done|by destruct width|].
    iIntros (x Hx). iNext. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (Z.quot (max_int i64) (unit_kind width)) 1 (uin_limit width));
      [by eapply val_to_of_Z|done|done|by destruct width|].
    iIntros (k Hk). iNext.
    iApply (wp_int_gt _ _ _ n (uin_limit width)); [done|by eapply val_to_of_Z|].
    iNext. by iApply ("Hnext" with "Hn HP").
  Qed.
End Math.
