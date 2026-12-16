From caesium Require Import proofmode.

Local Open Scope Z_scope.

(* Every 80-byte descriptor owns a 40-byte suffix. Choose the last
   byte of the four-address interval containing the suffix's start.
   This is inside the suffix even if alignment checks are disabled. *)
Definition view_index (p : loc) := p.2 / 4.
Definition view_offset (p : loc) := Z.to_nat (3 - p.2 mod 4).
Definition view_marker p := (p +ₗ 40) +ₗ Z.of_nat (view_offset p).

Lemma view_offset_lt p : (view_offset p < 40)%nat.
Proof.
  have Hmod := Z.mod_pos_bound p.2 4 ltac:(done).
  rewrite /view_offset. lia.
Qed.

Lemma view_marker_address p : (view_marker p).2 = 4 * view_index p + 43.
Proof.
  have Hmod := Z.mod_pos_bound p.2 4 ltac:(done).
  have Hdiv := Z.div_mod p.2 4 ltac:(done).
  rewrite /view_marker /view_offset /view_index /shift_loc /=. lia.
Qed.

Lemma view_index_range p :
  min_alloc_start ≤ p.2 ∧ p.2 + 80 ≤ max_alloc_end ->
  0 ≤ view_index p < 2^62.
Proof.
  intros [Hlo Hhi]. change (1 ≤ p.2) in Hlo. change (p.2 + 80 ≤ 2^64 - 2) in Hhi.
  rewrite /view_index. split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; try done.
  all: unfold addr in *; lia.
Qed.

Lemma indices_fit {A} (f : A -> Z) (xs : list A) top :
  0 ≤ top ->
  (∀ a, a ∈ xs -> 0 ≤ f a < top) ->
  (∀ a b, a ∈ xs -> b ∈ xs -> f a = f b -> a = b) ->
  NoDup xs -> Z.of_nat (length xs) ≤ top.
Proof.
  intros Htop Hrange Hinj Hnodup.
  set key := λ a, Z.to_nat (f a).
  have Hnd : NoDup (key <$> xs).
  { apply NoDup_fmap_2_strong; last done.
    intros a b Ha Hb. unfold key.
    have Ha' := Hrange a Ha. have Hb' := Hrange b Hb.
    intros Heq. apply Hinj; try done. lia. }
  have Hin : incl (key <$> xs) (seq 0 (Z.to_nat top)).
  { intros i Hi. apply list_elem_of_In in Hi. apply list_elem_of_fmap in Hi as (a & -> & Ha).
    apply list_elem_of_In. apply elem_of_seq. unfold key.
    have Ha' := Hrange a Ha. lia. }
  apply NoDup_ListNoDup in Hnd.
  have Hlen := NoDup_incl_length Hnd Hin.
  rewrite length_fmap length_seq in Hlen. lia.
Qed.

Lemma view_count_bound {A} (table : gmap loc A) :
  (∀ p, is_Some (table !! p) -> 0 ≤ view_index p < 2^62) ->
  (∀ p q, is_Some (table !! p) -> is_Some (table !! q) ->
    view_index p = view_index q -> p = q) ->
  0 ≤ Z.of_nat (size table) < max_int i64.
Proof.
  intros Hb Hd. set xs := elements (dom table : gset loc).
  have Hin : ∀ p, p ∈ xs -> is_Some (table !! p).
  { intros p. by rewrite /xs elem_of_elements elem_of_dom. }
  have Hlen : length xs = size table by apply size_dom.
  have Hcount : Z.of_nat (length xs) ≤ 2^62.
  { apply (indices_fit view_index); [done| | |apply NoDup_elements].
    - intros p Hp. by apply Hb, Hin.
    - intros p q Hp Hq. by apply Hd; apply Hin. }
  rewrite Hlen in Hcount. change (0 ≤ Z.of_nat (size table) < 2^63 - 1). lia.
Qed.
