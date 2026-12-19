From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell TruthOps.

Local Open Scope Z_scope.

Definition minimum_at it (a : loc) := (use{IntOp it} (Val a))%E.
Definition minimum_expr it a b :=
  IfE (IntOp i32) ((minimum_at it a) >{IntOp it, IntOp it, i32} (minimum_at it b))%E
    (minimum_at it b) (minimum_at it a).

Section Bounds.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The Py_MIN expansion evaluates the selected local a second time.
     Both signed Python lengths and unsigned byte counts use this shape. *)
  Lemma wp_field_minimum it a b j n Φ :
    integer_field a it j -∗ integer_field b it n -∗
    (∀ v, ⌜val_to_Z v it = Some (Z.min j n)⌝ -∗
      integer_field a it j -∗ integer_field b it n -∗ Φ v) -∗
    WP minimum_expr it a b {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hnext".
    rewrite /minimum_expr. set test := ((minimum_at it a) >{IntOp it, IntOp it, i32} (minimum_at it b))%E.
    wp_bind. subst test.
    iApply wp_left_operand. iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (w Hw) "Hb".
    iApply (wp_order _ _ _ _ _ true _ Hv Hw). iNext.
    destruct (bool_decide (j > n)) eqn:Hgreater.
    - apply bool_decide_eq_true_1 in Hgreater. rewrite Z.min_r; last lia.
      iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_read_integer with "Hb"). iIntros (r Hr) "Hb".
      by iApply ("Hnext" with "[] Ha Hb").
    - apply bool_decide_eq_false_1 in Hgreater. rewrite Z.min_l; last lia.
      iApply (wp_if_int _ _ _ _ _ 0); first done.
      iApply (wp_read_integer with "Ha"). iIntros (r Hr) "Ha".
      by iApply ("Hnext" with "[] Ha Hb").
  Qed.
End Bounds.
