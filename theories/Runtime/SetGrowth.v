From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop OnError Number
  HashInteger Calls ComparisonTrace Mutation ProbeOrder HashProbe SetInsertion SetAdd SetRemoval
  SetLayout.

(* At capacity eight the fifth insertion into an unused bucket
   reaches the resize threshold. The resize requests a table strictly
   larger than 4 * 5, so a CPython allocator is asked for 32 entries. *)
Definition four := initial (put (put (put (put empty 0 0) 1 1) 2 2) 3 3) Ordinary.
Definition five := published (hashed 1004 four) 1004 (Unused 4).
Definition failed := emit five (Resize 20).

Lemma fifth_slot :
  effect_at (look 1004) (hashed 1004 four) (Returned (Some (Unused 4))) (hashed 1004 four).
Proof.
  intros out after. rewrite first_at.
  apply (stop_at 1004 _ _ (Some (Unused 4))). done.
Qed.

Lemma resize_requested :
  growth (hashed 1004 four) 1004 (Unused 4) = Some 20%Z /\
  used (table five) = 5%Z /\ fill (table five) = 5%Z.
Proof. done. Qed.

Lemma resize_error :
  effect_at (add_key model receiver 1004) four (Raised OutOfMemory) failed.
Proof.
  intros out after. by rewrite (publish_at four 1004 _ fifth_slot) (proj1 resize_requested).
Qed.

Lemma visible_after_error :
  active_pair (table failed) (1004,1004) /\ members (table failed) = [0;1;2;3;1004] /\
    capacity (table failed) = 8%Z /\ history failed = [Hash 1004; Resize 20].
Proof.
  split; last done.
  exact (linked_active (table (hashed 1004 four)) (Unused 4) 1004 (hash 1004)).
Qed.

(* Key 24 visits two tombstones before passing the resident 16.
   Insertion selects the last tombstone and leaves fill unchanged. *)
Definition full := put (put (put empty 0 0) 1 8) 6 16.
Definition holes := initial (unlinked (unlinked full 0) 1) Ordinary.
Definition reused := published (hashed 24 holes) 24 (Reuse 1).

Lemma last_dummy :
  effect_at (look 24) (hashed 24 holes) (Returned (Some (Reuse 1))) (hashed 24 holes).
Proof.
  intros out after. rewrite first_at.
  set w := hashed 24 holes.
  rewrite (advance_at 24 (begin 24 w) w (later 1 (Some 0%Z)) ltac:(done)).
  rewrite (advance_at 24 (later 1 (Some 0%Z)) w (later 6 (Some 1%Z)) ltac:(done)).
  rewrite (advance_at 24 (later 6 (Some 1%Z)) w (later 7 (Some 1%Z)) ltac:(done)).
  apply (stop_at 24 _ _ (Some (Reuse 1))). done.
Qed.

Lemma reused_last :
  effect_at (add_key model receiver 24) holes (Returned tt) reused.
Proof. intros out after. by rewrite (publish_at holes 24 _ last_dummy). Qed.

Lemma preserved_fill :
  used (table reused) = 2%Z /\ fill (table reused) = 3%Z /\ fill (table holes) = 3%Z /\
    bucket_index (table reused) 0 = DeletedBucket /\
    resident_at (table reused) 1 = Some (1%Z,24) /\
    members (table reused) = [24;16].
Proof. repeat split; reflexivity. Qed.

Example growth_boundary :
  minimum_size 50000 = 200000%Z /\ minimum_size 50001 = 100002%Z.
Proof. done. Qed.
