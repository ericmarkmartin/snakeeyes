From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Probe Payload SequenceCheck UnicodeJoinSource
  UnicodeTailFrame UnicodeTailLoad UnicodeTailRead UnicodeTailPoints.

Local Open Scope Z_scope.

Definition ut_compare_at e f (equal : bool) left right :=
  BinOp (if equal then EqOp i32 else NeOp i32) (IntOp u32) (IntOp u32)
    (ut_read_at e (ut_lkind f) (ut_ldata f) left)
    (ut_read_at e (ut_rkind f) (ut_rdata f) right).

Definition ut_same (equal : bool) (a b : Z) :=
  if equal then bool_decide (a = b) else bool_decide (a ≠ b).

Lemma ut_offset_fits s t off i :
  character_count s ≤ max_int i64 -> ut_window s t off -> 0 ≤ i < character_count t ->
  (off+i) ∈ i64.
Proof. intros Hfit [Hoff Hn] Hi. change (-2^63 ≤ off+i ≤ max_int i64). lia. Qed.

Section Pair.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  (* The leading and trailing checks compare for equality. The
     mixed-width loop stops on inequality. All three checks read
     the first operand and return its loan before reading the second. *)
  Lemma ut_read_pair e f p q x y s t off i a b P R equal left right :
    ut_window s t off -> 0 ≤ i < character_count t ->
    s !! Z.to_nat (off + i) = Some a -> t !! Z.to_nat i = Some b ->
    ut_readable e p x s P -∗ ut_readable e q y t P -∗
    reads_size R left (off + i) -∗ reads_size R right i -∗
    reads_flag (ut_sides f p q x y ∗ P ∗ R) (ut_compare_at e f equal left right) (ut_same equal a b).
  Proof.
    iIntros ([Hoff _] Hi Ha Hb).
    iIntros "#Hx #Hy #Hl #Hr !>" (Φ) "([Hxside Hyside] & HP & HR) Hnext".
    iPoseProof (ut_fetch e (ut_lkind f) (ut_ldata f) p x s P R left (off+i) a ltac:(lia) Ha
      with "Hx Hl") as "#Hleft".
    iPoseProof (ut_fetch e (ut_rkind f) (ut_rdata f) q y t P R right i b ltac:(lia) Hb
      with "Hy Hr") as "#Hright".
    rewrite /ut_compare_at. iApply wp_left_operand.
    iApply ("Hleft" with "[$Hxside $HP $HR]"). iIntros (v Hv) "(Hxside & HP & HR)".
    iApply wp_right_operand. iApply ("Hright" with "[$Hyside $HP $HR]").
    iIntros (w Hw) "(Hyside & HP & HR)".
    iAssert (ut_sides f p q x y ∗ P ∗ R)%I with "[$Hxside $Hyside $HP $HR]" as "Hstate".
    destruct equal.
    - iApply (wp_int_eq _ _ _ _ _ _ Hv Hw). iNext.
      iApply ("Hnext" with "[] Hstate"). by rewrite i2v_bool_Some.
    - iApply (wp_int_ne _ _ _ _ _ _ Hv Hw). iNext.
      iApply ("Hnext" with "[] Hstate"). by rewrite i2v_bool_Some.
  Qed.
End Pair.
