From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack Ssize.
From SnakeEyes.CPython Require Import TruthOps LongWord GCMalloc.

Local Open Scope Z_scope.

(* One extra pointer-sized word is reserved before the values array.
   The limit is in elements. The allocator receives a count in bytes. *)
Definition su_limit := max_int i64 / 8 - 1.
Definition su_over (n m : nat) := bool_decide (Z.of_nat n > su_limit - Z.of_nat m).
Definition su_bytes (n m : nat) := (8 * S (n + m))%nat.

Lemma su_extent n m :
  su_over n m = false ↔ Z.of_nat (su_bytes n m) ≤ max_int i64.
Proof.
  rewrite /su_over bool_decide_eq_false /su_bytes.
  change (¬ (Z.of_nat n > 1152921504606846974 - Z.of_nat m) ↔
    Z.of_nat (8 * S (n+m)) ≤ 9223372036854775807). lia.
Qed.

Definition su_limit_expr :=
  (UnOp (CastOp $ IntOp i64) (IntOp size_t)
    (((UnOp (CastOp $ IntOp size_t) (IntOp i64) (i2v 9223372036854775807 i64))
      /{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t))
      -{IntOp size_t, IntOp size_t}
      (UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 1 i32))))%E.

Definition su_over_expr (a b c : loc) :=
  ((use{IntOp i64} (Val a)) >{IntOp i64, IntOp i64, i32}
    ((use{IntOp i64} (Val c)) -{IntOp i64, IntOp i64} (use{IntOp i64} (Val b))))%E.

Definition su_bytes_expr (a b : loc) :=
  (UnOp (CastOp $ IntOp u64) (IntOp size_t)
    ((UnOp (CastOp $ IntOp size_t) (IntOp i64)
      (((UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))
          +{IntOp i64, IntOp i64} (use{IntOp i64} (Val a)))
          +{IntOp i64, IntOp i64} (use{IntOp i64} (Val b))))
      ×{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Section Size.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ).

  Lemma wp_su_limit Φ :
    (∀ v, ⌜val_to_Z v i64 = Some su_limit⌝ -∗ Φ v) -∗ WP su_limit_expr {{ Φ }}.
  Proof.
    iIntros "HΦ". rewrite /su_limit_expr. iApply wp_operand.
    iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) size_t) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 8 (max_int i64 / 8)); [done|done|done|done|].
    iIntros (lim Hlim). iNext. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64 / 8) 1 su_limit);
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (u Hu). iNext. iApply (wp_integer_cast _ _ su_limit); [by eapply val_to_of_Z|done|].
    iIntros (v Hv). by iApply "HΦ".
  Qed.

  (* Subtraction stays in range even when the keyword count exceeds
     the limit. Testing the sum after adding would be too late. *)
  Lemma wp_su_over a b c n m Φ :
    number a n -∗ number b m -∗ number c su_limit -∗
    (number a n -∗ number b m -∗ c ↦|it_layout i64| -∗
      Φ (i2v (bool_to_Z (su_over n m)) i32)) -∗
    WP su_over_expr a b c {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hc HΦ". iDestruct "Ha" as (v [Ha Hv]) "Ha".
    iDestruct "Hb" as (u [Hb Hu]) "Hb". iDestruct "Hc" as (w [Hc Hw]) "Hc".
    rewrite /su_over_expr. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hw with "Hc"). iIntros "Hc".
    iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hb"). iIntros "Hb".
    iApply (wp_int_arithop _ _ _ _ su_limit m (su_limit - m)); [done|done|done| |].
    { pose proof (val_to_Z_in_range _ _ _ Hu) as [_ Hhi].
      change (Z.of_nat m ≤ 2^63-1) in Hhi.
      change (-2^63 ≤ 1152921504606846974 - m ≤ 2^63-1). lia. }
    iIntros (r Hr). iNext.
    iApply (wp_int_gt _ _ _ n (su_limit - m)); [done|by eapply val_to_of_Z|]. iNext.
    iApply ("HΦ" with "[Ha] [Hb] [Hc]").
    - iExists v. by iFrame.
    - iExists u. by iFrame.
    - by iApply (forget_int _ _ _ _ Hc Hw with "Hc").
  Qed.

  Lemma wp_su_bytes a b n m Φ :
    su_over n m = false -> number a n -∗ number b m -∗
    (∀ u, ⌜val_to_Z u u64 = Some (Z.of_nat (su_bytes n m))⌝ -∗
      number a n -∗ number b m -∗ Φ u) -∗ WP su_bytes_expr a b {{ Φ }}.
  Proof.
    iIntros (Hfit) "Ha Hb HΦ". iDestruct "Ha" as (v [Ha Hv]) "Ha".
    iDestruct "Hb" as (u [Hb Hu]) "Hb".
    apply su_extent in Hfit. change (Z.of_nat (8 * S (n+m)) ≤ 2^63-1) in Hfit.
    rewrite /su_bytes_expr. iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext. iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_int_arithop _ _ _ _ 1 n (1+n)); [done|done|done| |].
    { change (-2^63 ≤ 1+n ≤ 2^63-1). lia. }
    iIntros (r Hr). iNext. iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hb"). iIntros "Hb".
    iApply (wp_int_arithop _ _ _ _ (1+n) m (1+n+m)); [by eapply val_to_of_Z|done|done| |].
    { change (-2^63 ≤ 1+n+m ≤ 2^63-1). lia. }
    iIntros (s Hs). iNext.
    iApply (wp_integer_cast _ _ (1+n+m)); first by eapply val_to_of_Z.
    { change (0 ≤ 1+n+m ≤ 2^64-1). lia. }
    iIntros (t Ht).
    iApply (wp_int_arithop _ _ _ _ (1+n+m) 8 ((1+n+m)*8)); [done|done|done| |].
    { change (0 ≤ (1+n+m)*8 ≤ 2^64-1). lia. }
    iIntros (z Hz). iNext.
    iApply (wp_integer_cast _ _ ((1+n+m)*8)); first by eapply val_to_of_Z.
    { change (0 ≤ (1+n+m)*8 ≤ 2^64-1). lia. }
    iIntros (res Hres).
    iApply ("HΦ" with "[] [Ha] [Hb]").
    - iPureIntro. by rewrite Hres /su_bytes; f_equal; lia.
    - iExists v. by iFrame.
    - iExists u. by iFrame.
  Qed.
End Size.
