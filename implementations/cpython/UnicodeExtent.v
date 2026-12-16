From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeRecord UnicodeUnit ASCIIPrefix.

Local Open Scope Z_scope.

Definition payload_bytes c n := Z.to_nat (class_kind c * n).
Definition record_bytes c n := Z.to_nat (allocation_size c n).

Lemma new_extent_bytes c : Z.of_nat (new_extent c) = class_header c.
Proof. by destruct c. Qed.

Lemma payload_length c n :
  0 ≤ n -> Z.of_nat (payload_bytes c n) = class_kind c * n.
Proof.
  intros Hn. have [_ [[Hk _] _]] := class_footprint c.
  rewrite /payload_bytes Z2Nat.id; [done|nia].
Qed.

Lemma record_length c n :
  0 ≤ n -> Z.of_nat (record_bytes c n) = allocation_size c n.
Proof.
  intros Hn. have [Hh [[Hk _] _]] := class_footprint c.
  rewrite /record_bytes Z2Nat.id; first done. rewrite /allocation_size Hh.
  destruct (class_ascii c); nia.
Qed.

Lemma record_partition c n :
  0 ≤ n -> record_bytes c n =
    (new_extent c + payload_bytes c n + ly_size (it_layout (unit_type (class_width c))))%nat.
Proof.
  intros Hn. apply Nat2Z.inj. rewrite !Nat2Z.inj_add (record_length _ _ Hn)
    new_extent_bytes (payload_length _ _ Hn) /allocation_size.
  have -> : Z.of_nat (ly_size (it_layout (unit_type (class_width c)))) = class_kind c
    by destruct c. ring.
Qed.

Lemma unicode_word_alignment p : has_layout_loc p void* -> word_aligned p.
Proof.
  rewrite /has_layout_loc /aligned_to caesium_config.enforce_alignment_value.
  change ((8 | p.2) -> p.2 mod 8 = 0). by intros [k ->]; apply Z.mod_mul.
Qed.

Lemma unicode_word_offset p i :
  has_layout_loc p void* -> (8 | i) -> has_layout_loc (p +ₗ i) void*.
Proof.
  rewrite /has_layout_loc /aligned_to caesium_config.enforce_alignment_value.
  change ((8 | p.2) -> (8 | i) -> (8 | p.2 + i)). apply Z.divide_add_r.
Qed.

Lemma new_start_aligned p c :
  has_layout_loc p void* -> has_layout_loc (new_start p c) void*.
Proof.
  intros Hp. rewrite new_start_offset (proj1 (class_footprint c)).
  apply unicode_word_offset; first done.
  destruct (class_ascii c); [exists 5|exists 7]; done.
Qed.

Lemma new_end_aligned p c n :
  has_layout_loc p void* ->
  has_layout_loc (new_end p c n) (it_layout (unit_type (class_width c))).
Proof.
  intros Hp. have Hstart := new_start_aligned p c Hp.
  rewrite /new_end unit_offset /has_layout_loc /aligned_to
    caesium_config.enforce_alignment_value in Hstart |- *.
  change (8 | (new_start p c).2) in Hstart. destruct Hstart as [k Hk].
  destruct (class_width c).
  - change (1 | (new_start p c).2 + 1 * n). apply Z.divide_1_l.
  - change (2 | (new_start p c).2 + 2 * n). exists (4*k + n). lia.
  - change (4 | (new_start p c).2 + 4 * n). exists (2*k + n). lia.
Qed.
