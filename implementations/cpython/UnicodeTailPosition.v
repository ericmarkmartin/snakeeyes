From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import TruthOps ReserveCells IntegerCell Payload
  UnicodeClass UnicodeJoinSource UnicodeRegisters UnicodeTailFrame UnicodeTailRoute UnicodeTailLoad.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ut_direction_test f :=
  (if{IntOp i32, Some "#5"}: use{IntOp i32} (Val (ut_direction f)) >{IntOp i32, IntOp i32, i32} (i2v 0 i32)
   then Goto "#17" else Goto "#18")%E.

Section Position.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_ut_choose e f i j dir Φ :
    integer_field (ut_low f) i64 i -∗ integer_field (ut_high f) i64 j -∗
    integer_field (ut_direction f) i32 dir -∗ ut_pos f ↦|it_layout i64| -∗
    (integer_field (ut_low f) i64 i -∗ integer_field (ut_high f) i64 j -∗
      integer_field (ut_direction f) i32 dir -∗ integer_field (ut_pos f) i64 (ut_offset dir i j) -∗
      WPs Goto "#5" {{ ut_blocks e f, Φ }}) -∗
    WPs ut_direction_test f {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros "Hi Hj Hd Ho Hnext". rewrite /ut_direction_test. wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hd"). iIntros (d Hd) "Hd".
    iApply (wp_order _ _ _ dir 0 true _ Hd); first done. iNext. rewrite /ut_offset.
    destruct (decide (0 < dir)) as [Hpos|Hneg].
    - rewrite !bool_decide_true; try lia. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      ut_jump. wps_bind. iApply (wp_read_integer with "Hj"). iIntros (v Hv) "Hj".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Ho").
      by iApply ("Hnext" with "Hi Hj Hd").
    - rewrite !bool_decide_false; try lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      ut_jump. wps_bind. iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Ho").
      by iApply ("Hnext" with "Hi Hj Hd").
  Qed.

  Lemma wps_ut_load e f p q x y i j dir m P Φ :
    0 < m -> ut_access e p x P -∗ ut_access e q y P -∗
    reads_size P (call_ptr (ut_length e) q) m -∗ ut_args f p q i j dir -∗ ut_locals f -∗ P -∗
    (ut_args f p q i j dir -∗ ut_prepared f p q x y (ut_offset dir i j) (m-1) -∗ P -∗
      WPs Goto "#5" {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#4" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros (Hm) "Hx Hy Hlen (Hp & Hq & Hi & Hj & Hd)
      (Ht & Hrd & Hrk & Hld & Hl & Hlk & Ho) HP Hnext".
    ut_jump. iApply (wps_unicode_side with "Hx Hp [$Hlk $Hld] HP").
    iIntros "Hp Hleft HP". iApply (wps_unicode_side with "Hy Hq [$Hrk $Hrd] HP").
    iIntros "Hq Hright HP".
    iApply (wps_ut_last _ _ _ _ _ _ _ _ Hm with "Hlen HP Hq Hl").
    iIntros "HP Hq Hl". iApply (wps_ut_choose with "Hi Hj Hd Ho").
    iIntros "Hi Hj Hd Ho".
    by iApply ("Hnext" with "[$Hp $Hq $Hi $Hj $Hd] [$Hleft $Hright $Ho $Hl $Ht] HP").
  Qed.
End Position.
