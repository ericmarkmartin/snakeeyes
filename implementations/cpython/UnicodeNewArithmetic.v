From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeNewFrame UnicodeAllocationMath IntegerCell TruthOps.

Local Open Scope Z_scope.

Definition limit_expr f := limit_math (nu_header f) (nu_width f).
Definition allocation_expr f :=
  UnOp (CastOp (IntOp u64)) (IntOp i64)
    (allocation_math (nu_size f) (nu_header f) (nu_width f)).

Section Arithmetic.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_limit_expr f c Φ :
    new_sizes f c -∗ (∀ v, ⌜val_to_Z v i64 = Some (allocation_limit c)⌝ -∗
      new_sizes f c -∗ Φ v) -∗ WP limit_expr f {{ Φ }}.
  Proof. exact (wp_limit_math (nu_header f) (nu_width f) c Φ). Qed.

  Lemma wp_allocation_expr f c n Φ :
    0 < n -> n ≤ allocation_limit c ->
    integer_field (nu_size f) i64 n -∗ new_sizes f c -∗
    (∀ v, ⌜val_to_Z v u64 = Some (allocation_size c n)⌝ -∗
      integer_field (nu_size f) i64 n -∗ new_lengths f -∗ Φ v) -∗
    WP allocation_expr f {{ Φ }}.
  Proof.
    iIntros (Hn Hlimit) "Hn Hsizes Hnext".
    have Hcast := proj2 (proj2 (proj2 (allocation_fits c n Hn Hlimit))).
    rewrite /allocation_expr. iApply wp_operand.
    iApply (wp_allocation_math (nu_size f) (nu_header f) (nu_width f) _ _ _
      Hn Hlimit with "Hn Hsizes"). iIntros (z Hz) "Hn Hsizes".
    iApply (wp_integer_cast _ _ _ _ _ Hz Hcast).
    iIntros (v Hv). iApply ("Hnext" with "[] Hn [Hsizes]"); first done.
    by iApply (forget_sizes f c with "Hsizes").
  Qed.
End Arithmetic.
