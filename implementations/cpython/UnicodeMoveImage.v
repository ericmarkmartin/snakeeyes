From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeRecord UnicodeExtent
  UnicodeJoinText UnicodeCopyPair UnicodeCopyWriter.

Local Open Scope Z_scope.

Definition um_cache_bytes c (cache : val) :=
  if class_ascii c then cache = []
  else ∃ size, val_to_Z size i64 = Some 0 ∧ cache = size ++ val_of_loc NULL_loc.

(* Keep the actual bytes, including the pointer and the padding.
   The first eight bytes are overwritten by new_reference after
   both successful and unsuccessful reallocation attempts. *)
Definition um_header_image t c n (h : val) :=
  ∃ count size hash state pad cache : val,
    length count = 8%nat ∧ val_to_Z size i64 = Some n ∧
    val_to_Z hash i64 = Some (-1) ∧ val_to_Z state u8 = Some (class_state c) ∧
    length pad = 7%nat ∧ um_cache_bytes c cache ∧
    h = count ++ val_of_loc t ++ size ++ hash ++ state ++ pad ++ cache.

Definition um_terminated c s := uj_units c s ++ i2v 0 (unit_type (class_width c)).

Lemma um_cache_size c cache :
  um_cache_bytes c cache -> length cache = (if class_ascii c then 0 else 16)%nat.
Proof.
  rewrite /um_cache_bytes. destruct (class_ascii c).
  - by intros ->.
  - intros (size & Hsize & ->). by rewrite length_app (val_to_Z_length _ _ _ Hsize) val_of_loc_n_length.
Qed.

Lemma um_header_size t c n h :
  um_header_image t c n h -> length h = new_extent c.
Proof.
  intros (count & size & hash & state & pad & cache & Hcount & Hsize & Hhash & Hstate & Hpad & Hcache & ->).
  rewrite !length_app Hcount (val_to_Z_length _ _ _ Hsize) (val_to_Z_length _ _ _ Hhash)
    (val_to_Z_length _ _ _ Hstate) Hpad (um_cache_size _ _ Hcache) val_of_loc_n_length.
  by destruct c.
Qed.

Lemma um_record_size c h s :
  length h = new_extent c ->
  length (h ++ um_terminated c s) = record_bytes c (character_count s).
Proof.
  intros Hh. rewrite /um_terminated !length_app Hh uj_units_size
    (record_partition c (character_count s) ltac:(unfold character_count; lia)) /character_count.
  have Hz : length (i2v 0 (unit_type (class_width c))) =
      ly_size (it_layout (unit_type (class_width c))) by destruct c.
  lia.
Qed.

(* The retained prefix cuts at a whole code unit even on a shrink.
   The new trailing bytes have no assumed contents. *)
Lemma um_preserved c h s n raw :
  length h = new_extent c ->
  resized (max_int i64) (Some (h ++ um_terminated c s)) (allocation_size c (Z.of_nat n)) raw ->
  ∃ rest, raw = h ++ uj_units c (take n s) ++ rest ∧
    length rest = (payload_bytes c (Z.of_nat (n - length (take n s))) +
                   ly_size (it_layout (unit_type (class_width c))))%nat.
Proof.
  intros Hh [_ [Hnew Hprefix]].
  have Hlen : length raw = record_bytes c (Z.of_nat n).
  { apply Nat2Z.inj. by rewrite Hnew record_length; last lia. }
  set prefix := h ++ uj_units c (take n s).
  have Hpre : length prefix = (new_extent c + payload_bytes c (character_count (take n s)))%nat.
  { by rewrite /prefix length_app Hh uj_units_size. }
  have Hn : n = (length (take n s) + (n - length (take n s)))%nat by rewrite length_take; lia.
  have Hparts : payload_bytes c (Z.of_nat n) =
      (payload_bytes c (character_count (take n s)) +
       payload_bytes c (Z.of_nat (n - length (take n s))))%nat.
  { by rewrite -uj_payload_sum -Hn. }
  have Hafter := Hlen. rewrite (record_partition c (Z.of_nat n) ltac:(lia)) in Hafter.
  have Hbefore : h ++ um_terminated c s =
      prefix ++ (uj_units c (drop n s) ++ i2v 0 (unit_type (class_width c))).
  { rewrite /prefix /um_terminated -!app_assoc (app_assoc (uj_units c (take n s))
      (uj_units c (drop n s)) _) -uj_units_app take_drop. done. }
  unfold prefix_preserved in Hprefix.
  apply (f_equal (take (length prefix))) in Hprefix.
  rewrite Hbefore !take_take Nat.min_l in Hprefix; last by rewrite length_app; lia.
  rewrite take_app_length in Hprefix. exists (drop (length prefix) raw).
  split.
  - by rewrite -{1}(take_drop (length prefix) raw) -Hprefix /prefix -app_assoc.
  - rewrite length_drop. lia.
Qed.
