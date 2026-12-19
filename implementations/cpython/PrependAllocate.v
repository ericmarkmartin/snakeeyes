From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import TruthOps ListTake PrependCount.

Local Open Scope Z_scope.

Definition pp_bytes (a : loc) :=
  (UnOp (CastOp (IntOp u64)) (IntOp size_t)
    ((UnOp (CastOp (IntOp size_t)) (IntOp i64) (pp_total a))
       ×{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Definition pp_fits n := Z.of_nat (8 * S n)%nat ∈ u64.

Lemma pp_sum n :
  pp_fits n -> Z.of_nat n < max_int i64 ∧ Z.of_nat n * 8 ∈ u64.
Proof.
  rewrite /pp_fits Nat2Z.inj_mul (Nat2Z.inj_succ n).
  change (0 ≤ 8 * Z.succ (Z.of_nat n) ≤ 2^64 - 1 ->
    Z.of_nat n < 2^63 - 1 ∧ 0 ≤ Z.of_nat n * 8 ≤ 2^64 - 1). lia.
Qed.

Section Space.
  Context `{!refinedcG Σ}.

  (* Multiplication by the pointer width uses size_t, after the
     signed addition of one receiver. A wrap could underallocate. *)
  Lemma wp_pp_bytes a v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> val_to_Z v i64 = Some (Z.of_nat n) ->
    pp_fits n -> a ↦ v -∗
    (∀ r, ⌜val_to_Z r u64 = Some (Z.of_nat (8 * S n)%nat)⌝ -∗ a ↦ v -∗ Φ r) -∗
    WP pp_bytes a {{ Φ }}.
  Proof.
    intros Ha Hv Hfit. have [Hn _] := pp_sum _ Hfit.
    change (Z.of_nat n < 2^63-1) in Hn.
    have Hsum : Z.of_nat n + 1 ∈ i64.
    { change (-2^63 ≤ Z.of_nat n + 1 ≤ 2^63-1). lia. }
    have Hsize : Z.of_nat n + 1 ∈ size_t.
    { change (0 ≤ Z.of_nat n + 1 ≤ 2^64-1). lia. }
    have Hmul : Z.of_nat (8 * S n)%nat = (Z.of_nat n + 1) * 8.
    { rewrite Nat2Z.inj_mul (Nat2Z.inj_succ n). lia. }
    rewrite /pp_fits Hmul in Hfit.
    iIntros "Ha Hnext". rewrite /pp_bytes Hmul.
    iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_append_length _ _ _ _ Ha Hv Hsum with "Ha"). iIntros (u Hu) "Ha".
    iApply (wp_integer_cast _ _ _ _ _ Hu Hsize). iIntros (r Hr).
    iApply (wp_int_arithop _ _ _ _ (Z.of_nat n + 1) 8 ((Z.of_nat n + 1) * 8));
      [done|done|done|done|].
    iIntros (w Hw). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hw) Hfit). iIntros (bytes Hbytes).
    by iApply ("Hnext" with "[] Ha").
  Qed.
End Space.
