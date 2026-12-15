From caesium Require Import proofmode.

(* Reduce the integer less-than test in a generated status check. *)
Lemma wp_int_lt `{!refinedcG Σ} (v u : val) it n m (Φ : val -> iProp Σ) :
  val_to_Z v it = Some n ->
  val_to_Z u it = Some m ->
  ▷ Φ (i2v (bool_to_Z (bool_decide (n < m))) i32) -∗
  WP BinOp (LtOp i32) (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
Proof.
  iIntros (Hv Hu) "H".
  iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (n < m))) i32)); last done.
  intros σ result. split.
  - inversion 1; simplify_eq/=.
    all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
      rewrite val_of_Z_bool in H; congruence end.
  - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. done.
Qed.
