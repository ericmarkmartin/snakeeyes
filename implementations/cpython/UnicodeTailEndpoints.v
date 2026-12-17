From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import Probe UnicodeTailFrame UnicodeTailRoute UnicodeTailPoints
  UnicodeTailLoad UnicodeTailRead UnicodeTailPair.

Local Open Scope Z_scope.

Definition ut_last_seen (s t : text) off :=
  let last := character_count t - 1 in
  s !! Z.to_nat (off + last) = t !! Z.to_nat last.

Lemma ut_edge_first s t off a :
  s !! Z.to_nat (off + 0) = Some a -> t !! Z.to_nat 0 = Some a -> ut_seen s t off 1.
Proof. intros Ha Hb k Hk. have -> : k = 0 by lia. by rewrite Ha Hb. Qed.

Lemma ut_extend s t off i a :
  ut_seen s t off i -> s !! Z.to_nat (off + i) = Some a ->
  t !! Z.to_nat i = Some a -> ut_seen s t off (i+1).
Proof.
  intros Hseen Ha Hb k Hk. destruct (decide (i = k)) as [<-|Hne]; first by rewrite Ha Hb.
  apply Hseen. lia.
Qed.

Lemma ut_complete s t off i :
  ut_last_seen s t off -> ut_seen s t off i -> character_count t - 1 ≤ i ->
  ut_seen s t off (character_count t).
Proof.
  intros Htail Hseen Hlen k Hk.
  destruct (decide (k = character_count t - 1)) as [->|Hne]; first done.
  apply Hseen. lia.
Qed.

Definition ut_end_test e f :=
  ((ut_compare_at e f true (ut_at (ut_pos f)) ut_zero) &&{IntOp i32, IntOp i32, i32}
    (ut_compare_at e f true (ut_add f (ut_last f)) (ut_at (ut_last f))))%E.

Section Ends.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma ut_endpoints e f p q x y s t off P :
    character_count s ≤ max_int i64 -> ut_window s t off -> 0 < character_count t ->
    ut_readable e p x s P -∗ ut_readable e q y t P -∗
    ∃ flag : bool,
      ⌜if flag then ut_seen s t off 1 ∧ ut_last_seen s t off else ut_test s t off = 0⌝ ∗
      reads_flag (ut_sides f p q x y ∗ P ∗ ut_indices f off (character_count t - 1))
        (ut_end_test e f) flag.
  Proof.
    iIntros (Hmax Hwin Hn) "#Hx #Hy".
    set last := character_count t - 1.
    have Hzero : 0 ≤ 0 < character_count t by lia.
    have Hlast : 0 ≤ last < character_count t by lia.
    have [a [b [Ha Hb]]] := ut_points _ _ _ _ Hwin Hzero.
    have [c [d [Hc Hd]]] := ut_points _ _ _ _ Hwin Hlast.
    iExists (ut_same true a b && ut_same true c d). iSplit.
    - iPureIntro. rewrite /ut_same.
      destruct (bool_decide (a = b)) eqn:Hfirst.
      + apply bool_decide_eq_true_1 in Hfirst. subst b. simpl.
        destruct (bool_decide (c = d)) eqn:Hend.
        * apply bool_decide_eq_true_1 in Hend. subst d. split; first by eapply ut_edge_first.
          unfold ut_last_seen. fold last. by rewrite Hc Hd.
        * apply bool_decide_eq_false_1 in Hend. exact (ut_different _ _ _ _ _ _ Hwin Hlast Hc Hd Hend).
      + apply bool_decide_eq_false_1 in Hfirst. exact (ut_different _ _ _ _ _ _ Hwin Hzero Ha Hb Hfirst).
    - rewrite /ut_end_test. iApply flag_and.
      + iApply (ut_read_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hwin Hzero Ha Hb
          with "Hx Hy [] []"); [iApply ut_first_address|iApply ut_first_index].
      + iIntros "!>" (_). iApply (ut_read_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hwin Hlast Hc Hd
          with "Hx Hy [] []"); last iApply ut_index_value.
        iApply ut_index_address. exact (ut_offset_fits _ _ _ _ Hmax Hwin Hlast).
  Qed.
End Ends.
