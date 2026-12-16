From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch BufferAccess.
From SnakeEyes.CPython Require Import SequenceCheck ByteArrayConcatFrame
  ByteArrayConcatLength.

Local Open Scope Z_scope.

Section Release.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition ac_release_branch e p Q (active : bool) : iProp Σ :=
    if active then (WP call_ptr (ac_release e) p {{ _, view_space p ∗ Q }})%I
    else (view_space p ∗ Q)%I.

  (* The length is re-read after the preceding calls, even if acquisition
     failed. A callback may change the other descriptor before its turn. *)
  Definition ac_close e p Q :=
    (∃ n, ac_length p n ∗
      (ac_length p n -∗ ac_release_branch e p Q (bool_decide (n <> -1))))%I.

  Definition ac_done e s Q := ac_close e (ac_va s) (ac_close e (ac_vb s) Q).

  Lemma ac_skip e p Q : ac_unused p -∗ Q -∗ ac_close e p Q.
  Proof.
    iIntros "[Hlen Hview] HQ". iExists (-1). by iFrame.
  Qed.

  Lemma ac_active e p n Q :
    n <> -1 -> ac_length p n -∗
    (ac_length p n -∗ WP call_ptr (ac_release e) p {{ _, view_space p ∗ Q }}) -∗
    ac_close e p Q.
  Proof.
    iIntros (Hn) "Hlen Hrelease". iExists n.
    rewrite bool_decide_true // /ac_release_branch. by iFrame.
  Qed.

  Lemma wps_ac_test e p Q join yes no blocks Φ :
    ac_close e p Q -∗
    (∀ active, ac_release_branch e p Q active -∗
      WPs (if active then yes else no) {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}:
      (ac_read p) !={IntOp i64, IntOp i64, i32} ac_sentinel
      then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros "Hclose Hnext". iDestruct "Hclose" as (n) "[Hlen Hcase]".
    wps_bind. iApply wp_left_operand.
    iApply (wp_ac_length with "Hlen"). iIntros (v Hv) "Hlen".
    iApply wp_right_operand. iApply wp_ac_sentinel. iIntros (u Hu).
    iApply (wp_int_ne _ _ _ _ _ _ Hv Hu). iNext.
    iSpecialize ("Hnext" with "(Hcase Hlen)").
    destruct (bool_decide (n <> -1)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); [done|done].
    - iApply (wps_if _ _ _ _ _ _ _ 0); [done|done].
  Qed.
End Release.
