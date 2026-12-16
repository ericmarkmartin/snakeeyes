From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ShortCircuit IntegerCell UnicodeUnit UCS4Widen
  UnicodeCopyFrame UnicodeCopyCases.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition cw_test_kinds (a b : loc) x y :=
  ((BinOp (EqOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val a)) (i2v x i32))
    &&{IntOp i32, IntOp i32, i32}
    (BinOp (EqOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val b)) (i2v y i32)))%E.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Lemma wp_cw_kinds a b from to x y (Φ : val -> iProp Σ) :
    x ∈ i32 -> y ∈ i32 ->
    integer_field a i32 from -∗ integer_field b i32 to -∗
    (integer_field a i32 from -∗ integer_field b i32 to -∗
      Φ (i2v (bool_to_Z (bool_decide (from = x ∧ to = y))) i32)) -∗
    WP cw_test_kinds a b x y {{ Φ }}.
  Proof.
    iIntros (Hx Hy) "Ha Hb Hnext". rewrite /cw_test_kinds.
    iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply (wp_int_eq _ _ _ _ x _ Hv (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hx))). iNext.
    destruct (decide (from = x)) as [Hfrom|Hfrom].
    - rewrite (bool_decide_true (from = x)); last done. iApply wp_and_true. iApply wp_left_operand.
      iApply (wp_read_integer with "Hb"). iIntros (w Hw) "Hb".
      iApply (wp_int_eq _ _ _ _ y _ Hw (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hy))). iNext.
      destruct (decide (to = y)) as [Hto|Hto].
      + rewrite !bool_decide_true; try done.
        iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
      + rewrite !bool_decide_false; try naive_solver.
        iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
    - rewrite !bool_decide_false; try naive_solver. iApply wp_and_false.
      by iApply ("Hnext" with "Ha Hb").
  Qed.

  Lemma wps_cw_check a b from to x y yes no Q Φ :
    x ∈ i32 -> y ∈ i32 ->
    integer_field a i32 from -∗ integer_field b i32 to -∗
    (integer_field a i32 from -∗ integer_field b i32 to -∗
      WPs (if bool_decide (from = x ∧ to = y) then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, None}: cw_test_kinds a b x y then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hx Hy) "Ha Hb Hnext". wps_bind.
    iApply (wp_cw_kinds _ _ _ _ _ _ _ Hx Hy with "Ha Hb"). iIntros "Ha Hb".
    case_bool_decide.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hb").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha Hb").
  Qed.

  (* Run exactly the short-circuit tests preceding the selected arm. *)
  Lemma wps_cw_pick e f route Φ :
    integer_field (cc_from_kind f) i32 (unit_kind (cw_source route)) -∗
    integer_field (cc_to_kind f) i32 (unit_kind (cw_target route)) -∗
    (integer_field (cc_from_kind f) i32 (unit_kind (cw_source route)) -∗
     integer_field (cc_to_kind f) i32 (unit_kind (cw_target route)) -∗
     WPs Goto (cw_enter route) {{ cc_blocks e f, cc_post e f Φ }}) -∗
    WPs Goto "#9" {{ cc_blocks e f, cc_post e f Φ }}.
  Proof.
    iIntros "Ha Hb Hnext". cc_jump.
    iApply (wps_cw_check _ _ _ _ 1 2 with "Ha Hb"); [done|done|]. iIntros "Ha Hb".
    destruct route.
    - by iApply ("Hnext" with "Ha Hb").
    - cc_jump. iApply (wps_cw_check _ _ _ _ 1 4 with "Ha Hb"); [done|done|].
      iIntros "Ha Hb". by iApply ("Hnext" with "Ha Hb").
    - cc_jump. iApply (wps_cw_check _ _ _ _ 1 4 with "Ha Hb"); [done|done|].
      iIntros "Ha Hb". cc_jump.
      iApply (wps_cw_check _ _ _ _ 2 4 with "Ha Hb"); [done|done|].
      iIntros "Ha Hb". by iApply ("Hnext" with "Ha Hb").
  Qed.
End Dispatch.
