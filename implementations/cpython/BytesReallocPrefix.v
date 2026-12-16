From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import BytesNewRow.

Local Open Scope nat_scope.

(* The type pointer and payload prefix must survive realloc. The
   count, size, hash, padding and terminator are overwritten or
   uninitialized at the point when this relation is consumed. *)
Definition br_bytes (t : loc) (xs : val) n (raw : val) :=
  length raw = bytes_extent n ∧ length xs ≤ n ∧
    ∃ lo sz h rest : val, length lo = 8 ∧ length sz = 8 ∧ length h = 8 ∧
      raw = lo ++ val_of_loc t ++ sz ++ h ++ xs ++ rest.

Lemma br_prefix t xs before n after :
  br_bytes t xs (length xs) before ->
  resized (max_int i64) (Some before) (Z.of_nat (bytes_extent n)) after ->
  br_bytes t (take n xs) n after.
Proof.
  intros [Hlen [_ (lo & sz & h & rest & Hl & Hs & Hh & ->)]] [_ [Hnew Hprefix]].
  apply Nat2Z.inj in Hnew. split; first done.
  have Hkeep : length (take n xs) ≤ n by rewrite length_take; lia.
  split; first done.
  set head := lo ++ val_of_loc t ++ sz ++ h ++ take n xs.
  have Htype : length (val_of_loc t) = 8 by apply val_of_loc_n_length.
  have Hsize : length head = 32 + Nat.min n (length xs).
  { rewrite /head !length_app Htype Hl Hs Hh length_take. lia. }
  unfold prefix_preserved in Hprefix.
  apply (f_equal (take (length head))) in Hprefix.
  rewrite !take_take Nat.min_l in Hprefix; last first.
  { rewrite Hlen Hnew Hsize /bytes_extent. lia. }
  have Hbefore : lo ++ val_of_loc t ++ sz ++ h ++ xs ++ rest =
      head ++ (drop n xs ++ rest).
  { rewrite /head -!app_assoc (app_assoc (take n xs) (drop n xs) rest) take_drop. done. }
  rewrite {1}Hbefore take_app_length in Hprefix.
  exists lo, sz, h, (drop (length head) after). split; first done. split; first done.
  split; first done. rewrite -{1}(take_drop (length head) after) -Hprefix /head -!app_assoc. done.
Qed.
