From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen SequenceCheck ByteArrayConcatFrame.

Local Open Scope Z_scope.

Definition ac_failed e (a p : loc) :=
  ((Call (Val (ac_get e)) [use{PtrOp} (Val a); Val p; Val (i2v 0 i32)])
    !={IntOp i32, IntOp i32, i32} (i2v 0 i32))%E.

Definition ac_either e s :=
  LogicalOr (IntOp i32) (IntOp i32) i32 (ac_failed e (ac_a s) (ac_va s))
    (ac_failed e (ac_b s) (ac_vb s)).

Section Get.
  Context `{!refinedcG Σ}.
  Implicit Types (yes no : iProp Σ) (Φ : val -> iProp Σ).

  Definition ac_acquire e h p yes no :=
    (WP get_call (ac_get e) (h,p,i2v 0 i32) {{ v,
      ∃ n, ⌜int_value v n⌝ ∗ if bool_decide (n <> 0) then no else yes }})%I.

  (* Either nonzero status enters the diagnostic branch. The second
     acquisition is a continuation of the first successful one. *)
  Definition ac_visits e s p q yes no :=
    ac_acquire e p (ac_va s) (ac_acquire e q (ac_vb s) yes no) no.

  Lemma wp_ac_failed e a p h yes no Φ :
    pointer_word a h -∗ ac_acquire e h p yes no -∗
    (∀ failed : bool, pointer_word a h -∗ (if failed then no else yes) -∗
      Φ (i2v (bool_to_Z failed) i32)) -∗ WP ac_failed e a p {{ Φ }}.
  Proof.
    iIntros "Ha Hget Hnext". rewrite /ac_failed. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha". iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "Hget"). iIntros (v) "(%n & %Hv & Hpost)".
    iApply (wp_int_ne _ _ _ _ 0 _ Hv); first done. iNext.
    by iApply ("Hnext" with "Ha Hpost").
  Qed.

  Lemma wp_ac_either e s p q yes no Φ :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗ ac_visits e s p q yes no -∗
    (∀ failed : bool, pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
      (if failed then no else yes) -∗ Φ (i2v (bool_to_Z failed) i32)) -∗
    WP ac_either e s {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hget Hnext". rewrite /ac_either /LogicalOr. wp_bind.
    iApply (wp_ac_failed with "Ha Hget"). iIntros (failed) "Ha Hpost". destruct failed.
    - iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      by iApply ("Hnext" $! true with "Ha Hb Hpost").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. wp_bind.
      iApply (wp_ac_failed with "Hb Hpost"). iIntros (failed) "Hb Hpost".
      destruct failed.
      + iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
        by iApply ("Hnext" $! true with "Ha Hb Hpost").
      + iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
        by iApply ("Hnext" $! false with "Ha Hb Hpost").
  Qed.
End Get.
