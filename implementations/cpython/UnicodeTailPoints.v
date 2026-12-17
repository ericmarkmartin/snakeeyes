From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Slices.
From SnakeEyes.CPython Require Import UnicodeTailRoute.

Local Open Scope Z_scope.

Definition ut_window s t off := 0 ≤ off ∧ off + character_count t ≤ character_count s.
Definition ut_seen (s t : text) off i :=
  ∀ k, 0 ≤ k < i -> s !! Z.to_nat (off + k) = t !! Z.to_nat k.

Lemma ut_window_selected s t i j dir :
  ut_start s i ≤ ut_limit s t j ->
  ut_window s t (ut_offset dir (ut_start s i) (ut_limit s t j)).
Proof.
  have := ut_bounds s i j. rewrite /ut_window /ut_offset /ut_limit.
  destruct (bool_decide (0 < dir)); lia.
Qed.

Lemma ut_slice_window s t off : ut_window s t off ->
  ut_slice s t off = take (length t) (drop (Z.to_nat off) s).
Proof.
  rewrite /ut_window /character_count /ut_slice /segment /high /low /character_count.
  intros H. rewrite (Nat.min_r (length s) (Z.to_nat off)); last lia.
  have -> : (Nat.max (Z.to_nat off) (Nat.min (length s)
    (Z.to_nat (off + Z.of_nat (length t)))) - Z.to_nat off)%nat = length t by lia.
  done.
Qed.

Lemma ut_slice_length s t off : ut_window s t off -> length (ut_slice s t off) = length t.
Proof.
  intros H. rewrite ut_slice_window // length_take length_drop. rewrite /ut_window /character_count in H. lia.
Qed.

Lemma ut_lookup s t off i : ut_window s t off -> 0 ≤ i < character_count t ->
  ut_slice s t off !! Z.to_nat i = s !! Z.to_nat (off + i).
Proof.
  intros H Hi. rewrite ut_slice_window //.
  rewrite /ut_window /character_count in H; rewrite /character_count in Hi.
  rewrite lookup_take_lt; last lia. rewrite lookup_drop. f_equal. lia.
Qed.

Lemma ut_points s t off i : ut_window s t off -> 0 ≤ i < character_count t ->
  ∃ a b, s !! Z.to_nat (off + i) = Some a ∧ t !! Z.to_nat i = Some b.
Proof.
  rewrite /ut_window /character_count. intros H Hi.
  destruct (lookup_lt_is_Some_2 s (Z.to_nat (off + i)) ltac:(lia)) as [a Ha].
  destruct (lookup_lt_is_Some_2 t (Z.to_nat i) ltac:(lia)) as [b Hb].
  by exists a,b.
Qed.

Lemma ut_different s t off i a b :
  ut_window s t off -> 0 ≤ i < character_count t ->
  s !! Z.to_nat (off + i) = Some a -> t !! Z.to_nat i = Some b -> a ≠ b ->
  ut_test s t off = 0.
Proof.
  intros H Hi Ha Hb Hne. rewrite /ut_test /same_text. destruct list_eq_dec as [Heq|]; last done.
  rewrite -(ut_lookup _ _ _ _ H Hi) Heq Hb in Ha. by simplify_eq.
Qed.

Lemma ut_seen_test s t off :
  ut_window s t off -> ut_seen s t off (character_count t) -> ut_test s t off = 1.
Proof.
  intros H Hseen. have Heq : ut_slice s t off = t.
  { apply list_eq. intros i. destruct (decide (i < length t)%nat) as [Hi|Hi].
    - have Hrange : 0 ≤ Z.of_nat i < character_count t by rewrite /character_count; lia.
      rewrite -{1}(Nat2Z.id i) (ut_lookup _ _ _ _ H Hrange) (Hseen _ Hrange) Nat2Z.id. done.
    - rewrite !lookup_ge_None_2; first done. all: rewrite ?ut_slice_length //; lia. }
  rewrite /ut_test /same_text Heq. by destruct list_eq_dec.
Qed.

Lemma ut_empty s t off : ut_window s t off -> character_count t = 0 -> ut_test s t off = 1.
Proof.
  intros H Hlen. apply ut_seen_test; first done. intros k Hk. lia.
Qed.
