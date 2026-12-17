From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import TruthOps ReserveCells IntegerCell Payload
  UnicodeClass UnicodeJoinSource UnicodeJoinProbe UnicodeRegisters UnicodeTailFrame UnicodeTailRoute.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Load.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition ut_access e p x P :=
    unicode_access (ut_kind e) (ut_data e) p (class_kind (ui_class x)) (ui_payload p x) P.

  Definition ut_side k d p x :=
    unicode_registers_at k d (class_kind (ui_class x)) (ui_payload p x).

  Definition ut_sides f p q x y :=
    (ut_side (ut_lkind f) (ut_ldata f) p x ∗ ut_side (ut_rkind f) (ut_rdata f) q y)%I.

  Definition ut_indices f off last :=
    (integer_field (ut_pos f) i64 off ∗ integer_field (ut_last f) i64 last)%I.

  Definition ut_prepared f p q x y off last :=
    (ut_sides f p q x y ∗ ut_indices f off last ∗ ut_index f ↦|it_layout i64|)%I.

  Lemma ut_discard f p q x y off last :
    ut_prepared f p q x y off last -∗ ut_locals f.
  Proof.
    iIntros "([Hl Hr] & [Ho Hlast] & Hi)".
    iDestruct (unicode_release_registers with "Hl") as "[Hlk Hld]".
    iDestruct (unicode_release_registers with "Hr") as "[Hrk Hrd]".
    iDestruct (forget_integer with "Ho") as "Ho".
    iDestruct (forget_integer with "Hlast") as "Hlast". by iFrame.
  Qed.

  Lemma wps_ut_last e f q m P next Q Φ :
    0 < m -> reads_size P (call_ptr (ut_length e) q) m -∗ P -∗
    pointer_word (ut_sub f) q -∗ ut_last f ↦|it_layout i64| -∗
    (P -∗ pointer_word (ut_sub f) q -∗ integer_field (ut_last f) i64 (m-1) -∗
      WPs next {{ Q, Φ }}) -∗
    WPs (Val (ut_last f) <-{IntOp i64}
      (size_call_expr (ut_length e) (ut_sub f)) -{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)); next) {{ Q, Φ }}.
  Proof.
    iIntros (Hm) "Hlen HP Hq Hl Hnext". wps_bind. iApply wp_left_operand.
    iPoseProof (read_uj_value _ _ (ut_sub f) with "Hlen") as "#Hget".
    iApply ("Hget" with "[$Hq $HP]"). iIntros (v Hv) "[Hq HP]".
    iApply wp_right_operand. iApply (wp_integer_cast _ _ 1); [done|done|]. iIntros (u Hu).
    have Hfit : (m-1) ∈ i64.
    { have Hmax := val_to_Z_in_range _ _ _ Hv. change (-2^63 ≤ m ≤ 2^63-1) in Hmax.
      change (-2^63 ≤ m-1 ≤ 2^63-1). lia. }
    iApply (wp_int_arithop _ _ _ _ m 1 (m-1)); [done|done|done|done|]. iIntros (r Hr). iNext.
    iApply (wps_set_integer _ _ _ (m-1) with "Hl"); first by rewrite (val_to_of_Z _ _ _ _ Hr).
    by iApply ("Hnext" with "HP Hq").
  Qed.
End Load.
