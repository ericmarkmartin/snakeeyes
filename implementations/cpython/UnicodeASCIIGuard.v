From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell TruthOps SequenceCheck
  FeatureSizes Probe UnicodeJoinProbe UnicodeASCIIFrame UnicodeASCIIRight UnicodeASCIICursor.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition uca_nonzero b (f : var_name -> loc) :=
  LogicalAnd (IntOp u32) (IntOp u32) i32 (use{IntOp u32} (Val (f "chr")))%E
    (uca_promoted b (f "i") false).

Definition uca_longer e a (f : var_name -> loc) :=
  LogicalOr (IntOp u32) (IntOp u32) i32
    (UnOp (CastOp (IntOp u32)) (IntOp i32)
      (size_call_expr (uca_length e) a !={IntOp i64, IntOp i64, i32} (use{IntOp i64} (Val (f "i"))))%E)
    (use{IntOp u32} (Val (f "chr")))%E.

Section Tests.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (P : iProp Σ).

  (* A zero on the Unicode side skips the test of the octet. *)
  Lemma read_uca_nonzero b f q β bs i c y :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some y ->
    ⊢ reads_flag (integer_field (f "chr") u32 c ∗ uca_right b (f "i") q β bs i)
      (uca_nonzero b f) (uca_continue c (byte_val y)).
  Proof.
    iIntros (Hi Hlookup). iIntros "!>" (Φ) "[Hc HR] Hnext".
    rewrite /uca_nonzero /uca_continue /LogicalAnd. wp_bind.
    iApply (wp_read_integer with "Hc"). iIntros (v Hv) "Hc".
    iApply (wp_if_int _ _ _ _ _ _ Hv). destruct (bool_decide (c ≠ 0)); last first.
    { iApply @wp_value. by iApply ("Hnext" with "[] [$Hc $HR]"). }
    wp_bind. iApply (read_uca_promoted _ _ _ _ _ _ _ false Hi Hlookup with "HR").
    iIntros (w Hw) "HR". iApply (wp_if_int _ _ _ _ _ _ Hw).
    destruct (bool_decide (byte_val y ≠ 0)); iApply @wp_value;
      by iApply ("Hnext" with "[] [$Hc $HR]").
  Qed.

  Lemma read_uca_guard b f q β bs i c y :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some y ->
    ⊢ reads_flag (integer_field (f "chr") u32 c ∗ uca_right b (f "i") q β bs i)
      (negative_test (uca_nonzero b f)) (negb (uca_continue c (byte_val y))).
  Proof. intros Hi Hy. iApply flag_negate. by iApply read_uca_nonzero. Qed.

  (* A difference in lengths here means an embedded zero or a
     shorter C string, regardless of the saved Unicode character. *)
  Lemma read_uca_longer e a f p P n i c :
    reads_size P (call_ptr (uca_length e) p) n -∗
    reads_flag (pointer_word a p ∗ P ∗ integer_field (f "i") i64 i ∗ integer_field (f "chr") u32 c)
      (uca_longer e a f) (uca_left_longer n i c).
  Proof.
    iIntros "#Hlen !>" (Φ) "(Ha & HP & Hi & Hc) Hnext".
    iPoseProof (read_uj_value _ _ a with "Hlen") as "#Hget".
    rewrite /uca_longer /uca_left_longer /LogicalOr.
    set test := UnOp (CastOp (IntOp u32)) (IntOp i32)
      (size_call_expr (uca_length e) a !={IntOp i64, IntOp i64, i32} (use{IntOp i64} (Val (f "i"))))%E.
    wp_bind. subst test. iApply wp_operand. iApply wp_left_operand.
    iApply ("Hget" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    iApply wp_right_operand. iApply (wp_read_integer with "Hi"). iIntros (w Hw) "Hi".
    iApply (wp_int_ne _ _ _ _ _ _ Hv Hw). iNext. destruct (bool_decide (n ≠ i)).
    - iApply (wp_cast_int _ _ (i2v 1 u32) 1); [done|done|]. iNext.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      by iApply ("Hnext" with "[] [$Ha $HP $Hi $Hc]").
    - iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
      iApply (wp_if_int _ _ _ _ _ 0); first done. wp_bind.
      iApply (wp_read_integer with "Hc"). iIntros (u Hu) "Hc".
      iApply (wp_if_int _ _ _ _ _ _ Hu).
      destruct (bool_decide (c ≠ 0)); iApply @wp_value;
        by iApply ("Hnext" with "[] [$Ha $HP $Hi $Hc]").
  Qed.
End Tests.
