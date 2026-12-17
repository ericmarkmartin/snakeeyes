From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Slices.

Local Open Scope Z_scope.

Definition ut_start s i := adjust_bound (character_count s) i.
Definition ut_stop s j := Z.min (character_count s) (ut_start s j).
Definition ut_limit s t j := ut_stop s j - character_count t.
Definition ut_offset dir (start limit : Z) := if bool_decide (0 < dir) then limit else start.
Definition ut_slice (s t : text) off := segment s off (off + character_count t).
Definition ut_test s t off := same_text (ut_slice s t off) t.

Lemma ut_bounds s i j :
  0 ≤ ut_start s i ∧ 0 ≤ ut_stop s j ≤ character_count s.
Proof.
  rewrite /ut_stop /ut_start /adjust_bound /character_count.
  destruct (Z.ltb_spec i 0); destruct (Z.ltb_spec j 0); lia.
Qed.

(* In the specification all matches are enumerated. The tail test
   only needs the endpoint chosen by the sign of direction. *)
Lemma ut_matches s t i j off :
  In off (matches s t i j) ↔ ut_start s i ≤ off ≤ ut_limit s t j ∧ match_at s t off = true.
Proof.
  rewrite /matches /ut_limit /ut_stop /ut_start filter_In in_map_iff.
  split.
  - intros [[k [<- Hk]] Hmatch]. rewrite in_seq in Hk. split; [lia|done].
  - intros [[Hlo Hhi] Hmatch]. split; last done.
    exists (Z.to_nat (off - adjust_bound (character_count s) i)).
    rewrite in_seq. lia.
Qed.

Lemma ut_search s t i j dir :
  search (Tail dir) s t i j =
    if bool_decide (ut_limit s t j < ut_start s i) then 0
    else ut_test s t (ut_offset dir (ut_start s i) (ut_limit s t j)).
Proof.
  have Hdir : (0 <? dir) = bool_decide (0 < dir).
  { apply Bool.eq_true_iff_eq. by rewrite Z.ltb_lt bool_decide_eq_true. }
  rewrite /search Hdir. fold (ut_start s i) (ut_start s j) (ut_stop s j) (ut_limit s t j).
  set off := ut_offset dir (ut_start s i) (ut_limit s t j).
  change ((if in_dec Z.eq_dec off (matches s t i j) then 1 else 0) =
    if bool_decide (ut_limit s t j < ut_start s i) then 0 else ut_test s t off).
  have Hoff : ut_start s i ≤ ut_limit s t j -> ut_start s i ≤ off ≤ ut_limit s t j.
  { rewrite /off /ut_offset. case_bool_decide; lia. }
  destruct (in_dec Z.eq_dec off (matches s t i j)) as [H|H].
  - apply ut_matches in H. destruct H as [Hb H].
    rewrite bool_decide_false; last lia.
    rewrite /ut_test /ut_slice /same_text. rewrite /match_at in H. by destruct list_eq_dec.
  - destruct (bool_decide (ut_limit s t j < ut_start s i)) eqn:Hlimit; first done.
    apply bool_decide_eq_false in Hlimit. rewrite /ut_test /ut_slice /same_text.
    destruct list_eq_dec as [Heq|Hne]; last done. exfalso. apply H.
    apply ut_matches. split; first by apply Hoff; lia. rewrite /match_at. by destruct list_eq_dec.
Qed.
