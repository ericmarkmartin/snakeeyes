From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import TruthOps ReserveCells IntegerCell UCS4Widen
  UnicodeClass UnicodeExtent UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition clone_bytes (api a k : loc) :=
  UnOp (CastOp (IntOp u64)) (IntOp i64)
    ((use{IntOp i64} (Val k)) ×{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32)
        (Call (Val api) [use{PtrOp} (Val a)])))%E.

(* The cast to size_t follows a signed multiplication. The successful
   PyUnicode_New check is stronger than both integer range requirements. *)
Lemma payload_range n c :
  0 ≤ n ≤ allocation_limit c ->
  n * class_kind c ∈ i64 ∧ n * class_kind c ∈ u64.
Proof.
  intros [Hn Hfit]. apply allocation_limit_exact in Hfit.
  have [Hhead [[Hlo Hhi] _]] := class_footprint c.
  have Hpositive : 0 < class_header c by rewrite Hhead; destruct (class_ascii c); done.
  rewrite /allocation_size in Hfit.
  change (max_int i64) with 9223372036854775807 in Hfit.
  change (-9223372036854775808 ≤ n * class_kind c ≤ 9223372036854775807 ∧
    0 ≤ n * class_kind c ≤ 18446744073709551615). nia.
Qed.

Section Bytes.
  Context `{!refinedcG Σ}.

  Lemma wp_clone_bytes api a k p n c (P : iProp Σ) (Φ : val -> iProp Σ) :
    0 ≤ n ≤ allocation_limit c ->
    uj_value P (call_ptr api p) i32 (class_kind c) -∗
    pointer_word a p -∗ integer_field k i64 n -∗ P -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat (payload_bytes c n))⌝ -∗
      pointer_word a p -∗ integer_field k i64 n -∗ P -∗ Φ v) -∗
    WP clone_bytes api a k {{ Φ }}.
  Proof.
    iIntros (Hrange) "#Hkind Ha Hn HP Hnext".
    have [Hi Hu] := payload_range n c Hrange.
    have Hk : class_kind c ∈ i64 by destruct c.
    rewrite /clone_bytes. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hkind" with "HP"). iIntros (w Hw) "HP".
    iApply (wp_integer_cast _ _ _ _ _ Hw Hk). iIntros (u Hcast).
    iApply (wp_int_arithop _ _ _ _ n (class_kind c) (n * class_kind c));
      [exact Hv|exact Hcast|done|done|].
    iIntros (prod Hprod). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hprod) Hu). iIntros (r Hr).
    iApply ("Hnext" with "[] Ha Hn HP"). iPureIntro.
    by rewrite payload_length; [rewrite Z.mul_comm|lia].
  Qed.
End Bytes.
