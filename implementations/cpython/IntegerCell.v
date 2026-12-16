From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Export TypeSpec.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import TruthOps.

(* A full cell with a known numeric value. Width and provenance remain
   observable to the implementation, while arithmetic only uses val_to_Z. *)
Section IntegerCell.
  Context `{!refinedcG Σ}.

  Lemma forget_integer k it n :
    integer_field k it n -∗ k ↦|it_layout it|.
  Proof.
    iIntros "(%Hk & %v & %Hv & Hk)". by iApply (forget_int _ _ _ _ Hk Hv with "Hk").
  Qed.

  Lemma wp_read_integer k it n (Φ : val -> iProp Σ) :
    integer_field k it n -∗
    (∀ v, ⌜val_to_Z v it = Some n⌝ -∗ integer_field k it n -∗ Φ v) -∗
    WP (use{IntOp it} (Val k))%E {{ Φ }}.
  Proof.
    iIntros "(%Hk & %v & %Hv & Hk) Hnext".
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply ("Hnext" with "[] [Hk]"); first done. iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_set_integer k it v n s Q Φ :
    val_to_Z v it = Some n ->
    k ↦|it_layout it| -∗
    (integer_field k it n -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp it} Val v; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hv) "Hk Hnext".
    iApply (wps_store _ _ _ (IntOp it) with "Hk"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hk) "Hk". iApply "Hnext". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_set_cast k it it' n s Q Φ :
    val_to_Z (i2v n it') it' = Some n -> n ∈ it ->
    k ↦|it_layout it| -∗
    (integer_field k it n -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp it} UnOp (CastOp (IntOp it)) (IntOp it') (i2v n it'); s) {{ Q, Φ }}.
  Proof.
    iIntros (Hv Hn) "Hk Hnext". wps_bind.
    iApply (wp_integer_cast _ _ _ _ _ Hv Hn). iIntros (v Hcast).
    by iApply (wps_set_integer _ _ _ _ _ _ _ Hcast with "Hk Hnext").
  Qed.

  Lemma wps_if_flag k (flag : bool) join yes no Q Φ :
    integer_field k i32 (bool_to_Z flag) -∗
    (integer_field k i32 (bool_to_Z flag) -∗ WPs (if flag then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: use{IntOp i32} (Val k) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros "Hk Hnext". wps_bind.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    destruct flag.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply "Hnext".
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply "Hnext".
  Qed.
End IntegerCell.
