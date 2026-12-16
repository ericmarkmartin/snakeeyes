From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Payload TruthOps
  UnicodeJoinProbe UnicodeJoinMeasure.

Local Open Scope Z_scope.

Definition ur_minimum api a b :=
  IfE (IntOp i32)
    ((uj_local b) >{IntOp i64, IntOp i64, i32} (size_call_expr api a))%E
    (size_call_expr api a) (uj_local b).

Section Minimum.
  Context `{!refinedcG Σ}.

  (* Py_MIN is a macro. If the request grows, the selected length
     is read from the original object a second time. *)
  Lemma wp_ur_minimum api a b p n old (P : iProp Σ) (Φ : val -> iProp Σ) :
    reads_size P (call_ptr api p) (Z.of_nat old) -∗
    pointer_word a p -∗ integer_field b i64 (Z.of_nat n) -∗ P -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (Nat.min n old))⌝ -∗
      pointer_word a p -∗ b ↦|it_layout i64| -∗ P -∗ Φ v) -∗
    WP ur_minimum api a b {{ Φ }}.
  Proof.
    iIntros "#Hlen Ha Hb HP Hnext".
    iPoseProof (read_uj_value _ _ a i64 (Z.of_nat old) with "Hlen") as "#Hread".
    rewrite /ur_minimum. set test := ((uj_local b) >{IntOp i64, IntOp i64, i32}
      (size_call_expr api a))%E. wp_bind. subst test.
    iApply wp_left_operand. iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply ("Hread" with "[$Ha $HP]"). iIntros (w Hw) "[Ha HP]".
    iApply (wp_order _ _ _ _ _ true _ Hv Hw). iNext.
    destruct (bool_decide (Z.of_nat n > Z.of_nat old)) eqn:Hgreater.
    - apply bool_decide_eq_true_1 in Hgreater. rewrite Nat.min_r; last lia.
      iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply ("Hread" with "[$Ha $HP]"). iIntros (r Hr) "[Ha HP]".
      iApply ("Hnext" with "[] Ha [Hb] HP"); first done. by iApply forget_integer.
    - apply bool_decide_eq_false_1 in Hgreater. rewrite Nat.min_l; last lia.
      iApply (wp_if_int _ _ _ _ _ 0); first done.
      iApply (wp_read_integer with "Hb"). iIntros (r Hr) "Hb".
      iApply ("Hnext" with "[] Ha [Hb] HP"); first done. by iApply forget_integer.
  Qed.
End Minimum.
