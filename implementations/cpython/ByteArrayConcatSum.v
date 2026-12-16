From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import GCMalloc Payload SizeSum ByteArrayConcatLength.

Local Open Scope Z_scope.

Definition ac_plus_from (lhs : expr) q := (lhs +{IntOp i64, IntOp i64} (ac_read q))%E.
Definition ac_overflow_from (lhs : expr) q :=
  (lhs >{IntOp i64, IntOp i64, i32}
    ((i2v (max_int i64) i64) -{IntOp i64, IntOp i64} (ac_read q)))%E.

Definition ac_plus p q := ac_plus_from (ac_read p) q.
Definition ac_overflow p q := ac_overflow_from (ac_read p) q.

Section Sum.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ).

  Lemma ac_size p n : ⊢ reads_size (ac_length p n) (ac_read p) n.
  Proof.
    iIntros "!>" (Φ) "Hlen Hnext". by iApply (wp_ac_length with "Hlen Hnext").
  Qed.

  (* Ordinary concat compares two descriptor lengths. The in-place
     bytes path has already saved the first length in a local. *)
  Lemma wp_ac_plus_from lhs q (P : iProp Σ) n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    reads_size P lhs (Z.of_nat n) -∗ P -∗ ac_length q (Z.of_nat m) -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      P -∗ ac_length q (Z.of_nat m) -∗ Φ v) -∗
    WP ac_plus_from lhs q {{ Φ }}.
  Proof.
    iIntros (Hbound) "Hleft Hp Hq Hnext".
    iApply (wp_ssize_add _ _ _ _ _ _ _ Hbound with "Hleft [] Hp Hq Hnext"). iApply ac_size.
  Qed.

  Lemma wp_ac_plus p q n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗ Φ v) -∗
    WP ac_plus p q {{ Φ }}.
  Proof.
    iIntros (Hbound) "Hp Hq Hnext".
    iApply (wp_ac_plus_from _ _ _ _ _ _ Hbound with "[] Hp Hq Hnext"). iApply ac_size.
  Qed.

  Lemma wp_ac_overflow_from lhs q (P : iProp Σ) n m Φ :
    reads_size P lhs (Z.of_nat n) -∗ P -∗ ac_length q (Z.of_nat m) -∗
    (P -∗ ac_length q (Z.of_nat m) -∗
      Φ (i2v (bool_to_Z (bool_decide (Z.of_nat (n + m) > max_int i64))) i32)) -∗
    WP ac_overflow_from lhs q {{ Φ }}.
  Proof.
    iIntros "Hleft Hp Hq Hnext".
    iApply (wp_ssize_overflow with "Hleft [] Hp Hq Hnext"). iApply ac_size.
  Qed.

  Lemma wp_ac_overflow p q n m Φ :
    ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗
    (ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗
      Φ (i2v (bool_to_Z (bool_decide (Z.of_nat (n + m) > max_int i64))) i32)) -∗
    WP ac_overflow p q {{ Φ }}.
  Proof.
    iIntros "Hp Hq Hnext".
    iApply (wp_ac_overflow_from with "[] Hp Hq Hnext"). iApply ac_size.
  Qed.
End Sum.
