From caesium Require Import proofmode.

(* Short-circuit conjunction of integer truth tests in the extracted C.
   A false left operand needs no proof obligations on the right. *)
Section ShortCircuit.
  Context `{!refinedcG Σ}.

  Lemma wp_and_left left right (Φ : val -> iProp Σ) :
    WP left {{ v, WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val v) right {{ Φ }} }} -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32 left right {{ Φ }}.
  Proof.
    iIntros "H". rewrite /LogicalAnd. wp_bind. done.
  Qed.

  Lemma wp_and_true right (Φ : val -> iProp Σ) :
    WP right {{ v, WP IfE (IntOp i32) (Val v) (i2v 1 i32) (i2v 0 i32) {{ Φ }} }} -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val (i2v 1 i32)) right {{ Φ }}.
  Proof.
    iIntros "Hread". rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 1); first done.
    wp_bind. done.
  Qed.

  Lemma wp_and_false right (Φ : val -> iProp Σ) :
    Φ (i2v 0 i32) -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val (i2v 0 i32)) right {{ Φ }}.
  Proof.
    iIntros "H". rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 0); first done.
    by iApply @wp_value.
  Qed.
End ShortCircuit.
