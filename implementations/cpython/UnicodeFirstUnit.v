From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields Probe ReserveCells IntegerCell UnicodeUnit
  UCS4Input UCS4Widen.

Local Open Scope Z_scope.

Definition uk_size_eq (b : loc) k :=
  BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val b))%E
    (UnOp (CastOp (IntOp i64)) (IntOp i32) (Val (i2v k i32))).

Definition uk_first (a : loc) width :=
  (use{IntOp (unit_type width)} (ucs_at a width 0))%E.

Section First.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma read_uk_size b n k :
    k = 0 ∨ k = 1 ->
    ⊢ reads_flag (integer_field b i64 n) (uk_size_eq b k) (bool_decide (n = k)).
  Proof.
    intros Hk. iIntros "!>" (Φ) "Hb Hnext".
    rewrite /uk_size_eq. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v k i64) k);
      [by destruct Hk as [-> | ->]|by destruct Hk as [-> | ->]|]. iNext.
    iApply (wp_int_eq _ _ _ n k); [done|by destruct Hk as [-> | ->]|]. iNext.
    iApply ("Hnext" with "[] Hb"). by iPureIntro; apply i2v_bool_Some.
  Qed.

  Lemma wp_uk_first a p width q c Φ :
    has_layout_loc p (it_layout (unit_type width)) -> c ∈ unit_type width ->
    pointer_word a p -∗ p ↦{q} native_units width [c] -∗
    (pointer_word a p -∗ p ↦{q} native_units width [c] -∗ Φ (i2v c (unit_type width))) -∗
    WP uk_first a width {{ Φ }}.
  Proof.
    iIntros (Hp Hc) "Ha Hbytes Hnext".
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hc).
    iEval (rewrite /native_units /= app_nil_r) in "Hbytes".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
    iPoseProof (read_ucs_at a p width 0 ltac:(done) with "[Hb]") as "#Hread";
      first by rewrite source_at_zero.
    iEval (rewrite source_at_zero) in "Hread".
    rewrite /uk_first. wp_bind. iApply ("Hread" with "Ha"). iIntros "Ha".
    iApply (wp_deref with "Hbytes"); [by right|apply val_to_of_loc|done|exact (i2v_length _ _)|].
    iNext. iIntros (st) "Hbytes". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("Hnext" with "Ha [Hbytes]"). by rewrite /native_units /= app_nil_r.
  Qed.
End First.
