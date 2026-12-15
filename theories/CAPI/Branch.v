From caesium Require Import proofmode.

(* Reduce the integer equality test in a generated status check. *)
Lemma wp_int_eq `{!refinedcG Σ} (v u : val) it n m (Φ : val -> iProp Σ) :
  val_to_Z v it = Some n ->
  val_to_Z u it = Some m ->
  ▷ Φ (i2v (bool_to_Z (bool_decide (n = m))) i32) -∗
  WP BinOp (EqOp i32) (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
Proof.
  iIntros (Hv Hu) "H".
  iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (n = m))) i32)); last done.
  intros σ result. split.
  - inversion 1; simplify_eq/=.
    all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
      rewrite val_of_Z_bool in H; congruence end.
  - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. done.
Qed.

(* Calls in the left operand can have effects. Bind that expression
   before reducing the comparison of the two returned values. *)
Lemma wp_left_operand `{!refinedcG Σ} op ot1 ot2 (lhs rhs : expr) (Φ : val -> iProp Σ) :
  WP lhs {{ v, WP BinOp op ot1 ot2 (Val v) rhs {{ Φ }} }} -∗
  WP BinOp op ot1 ot2 lhs rhs {{ Φ }}.
Proof.
  iIntros "H". rewrite /wp/wp_expr_wp.
  have -> : coerce_rtexpr (BinOp op ot1 ot2 lhs rhs) =
    fill [ExprCtx (BinOpLCtx op ot1 ot2 (coerce_rtexpr rhs))] (coerce_rtexpr lhs) by done.
  iApply wp_bind. by iApply "H".
Qed.

Lemma wp_right_operand `{!refinedcG Σ} op ot ot' (lhs : val) (rhs : expr) (Φ : val -> iProp Σ) :
  WP rhs {{ v, WP BinOp op ot ot' (Val lhs) (Val v) {{ Φ }} }} -∗
  WP BinOp op ot ot' (Val lhs) rhs {{ Φ }}.
Proof. iIntros "Hrhs". wp_bind. done. Qed.

Lemma wp_operand `{!refinedcG Σ} op ot (inner : expr) (Φ : val -> iProp Σ) :
  WP inner {{ v, WP UnOp op ot (Val v) {{ Φ }} }} -∗ WP UnOp op ot inner {{ Φ }}.
Proof.
  iIntros "H". rewrite /wp/wp_expr_wp.
  have -> : coerce_rtexpr (UnOp op ot inner) =
    fill [ExprCtx (UnOpCtx op ot)] (coerce_rtexpr inner) by done.
  iApply wp_bind. by iApply "H".
Qed.
