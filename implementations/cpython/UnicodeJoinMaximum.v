From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import GCMalloc Payload IntegerCell UnicodeClass
  UnicodeMaximum UnicodeJoinFrame UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition join_class c d := if decide (class_limit c > class_limit d) then c else d.

Lemma join_limit c d :
  class_limit (join_class c d) = Z.max (class_limit c) (class_limit d).
Proof. rewrite /join_class. case_decide; lia. Qed.

Lemma join_width c d :
  class_kind (join_class c d) = Z.max (class_kind c) (class_kind d).
Proof. by destruct c, d. Qed.

Definition uj_larger (a b : loc) :=
  IfE (IntOp i32)
    ((use{IntOp u32} (Val a)) >{IntOp u32, IntOp u32, i32} (use{IntOp u32} (Val b)))%E
    (use{IntOp u32} (Val a))%E (use{IntOp u32} (Val b))%E.

Section Limits.
  Context `{!refinedcG Σ}.

  Lemma wp_uj_larger a b x y (Φ : val -> iProp Σ) :
    integer_field a u32 x -∗ integer_field b u32 y -∗
    (∀ v, ⌜val_to_Z v u32 = Some (Z.max x y)⌝ -∗
      a ↦|it_layout u32| -∗ b ↦|it_layout u32| -∗ Φ v) -∗
    WP uj_larger a b {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hnext". rewrite /uj_larger.
    set test := ((use{IntOp u32} (Val a)) >{IntOp u32, IntOp u32, i32}
      (use{IntOp u32} (Val b)))%E. wp_bind. subst test.
    iApply wp_left_operand. iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (w Hw) "Hb".
    iApply (wp_int_gt _ _ _ _ _ _ Hv Hw). iNext.
    case_bool_decide as Horder.
    - iApply (wp_if_int _ _ _ _ _ 1); first done. rewrite Z.max_l; last lia.
      iApply (wp_read_integer with "Ha"). iIntros (r Hr) "Ha".
      iApply ("Hnext" with "[] [Ha] [Hb]"); [done|by iApply forget_integer|by iApply forget_integer].
    - iApply (wp_if_int _ _ _ _ _ 0); first done. rewrite Z.max_r; last lia.
      iApply (wp_read_integer with "Hb"). iIntros (r Hr) "Hb".
      iApply ("Hnext" with "[] [Ha] [Hb]"); [done|by iApply forget_integer|by iApply forget_integer].
  Qed.

  (* MAX_CHAR_VALUE returns the representable limit of a class. No
     scan of the actual input bytes is involved in choosing the result. *)
  Lemma wps_uj_max e s p q c d (P : iProp Σ) tail Q Φ :
    uj_value P (call_ptr (uj_max e) p) u32 (class_limit c) -∗
    uj_value P (call_ptr (uj_max e) q) u32 (class_limit d) -∗
    uj_args s p q -∗ uj_maxima s -∗ P -∗
    (uj_args s p q -∗ integer_field (uj_a s) u32 (class_limit (join_class c d)) -∗
      uj_b s ↦|it_layout u32| -∗ P -∗ WPs tail {{ Q, Φ }}) -∗
    WPs (Val (uj_a s) <-{IntOp u32} size_call_expr (uj_max e) (uj_left s);
      Val (uj_b s) <-{IntOp u32} size_call_expr (uj_max e) (uj_right s);
      Val (uj_a s) <-{IntOp u32} uj_larger (uj_a s) (uj_b s); tail) {{ Q, Φ }}.
  Proof.
    iIntros "Hleft Hright [Ha Hb] [Hx Hy] HP Hnext".
    iApply (wps_uj_save with "Hleft Ha HP Hx"). iIntros "Ha HP Hx".
    iApply (wps_uj_save with "Hright Hb HP Hy"). iIntros "Hb HP Hy".
    wps_bind. iApply (wp_uj_larger with "Hx Hy"). iIntros (v Hv) "Hx Hy".
    rewrite -join_limit in Hv.
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hx"). iIntros "Hx".
    by iApply ("Hnext" with "[$Ha $Hb] Hx Hy HP").
  Qed.
End Limits.
