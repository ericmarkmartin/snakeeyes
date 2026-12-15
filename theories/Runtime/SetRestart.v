From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop OnError Number
  HashInteger Calls ComparisonTrace Mutation ProbeOrder HashProbe SetInsertion SetAdd SetRemoval
  SetLayout.

(* The two callbacks return false. One removes the pinned resident,
   while the other fills a previously remembered tombstone. *)
Definition compared w := release 32 (compare 32 33 w).
Definition at_zero := later 0 None.
Definition at_one := later 1 (Some 0%Z).
Definition at_six := later 6 (Some 0%Z).
Definition at_one_again := later 1 None.
Definition at_six_again := later 6 None.

Lemma checked_at c w i next :
  inspect 33 c w = Compare 0 i 32 ->
  review probes receiver (hash 33) c 0 i 32 false (compared w) = inl next ->
  forall out after, walking 33 c w out after <-> walking 33 next (compared w) out after.
Proof.
  intros Hcheck Hnext out after.
  have Hstep : effect_at (step 33 c) w (Returned (inl next)) (compared w).
  { rewrite -Hnext.
    apply (compare_at probes receiver 33 _ _ _ 0 i 32 false (compare 32 33 w));
      [done|apply false_equality|by intros]. }
  by rewrite /walking (iterate_at _ _ _ _ _ Hstep).
Qed.

Definition occupied := initial (put empty 0 32) RemoveResident.
Definition vacancy := compared (hashed 33 occupied).
Definition after_removal := published vacancy 33 (Reuse 0).

Lemma stale_comparison :
  effect_at (look 33) (hashed 33 occupied) (Returned (Some (Reuse 0))) vacancy.
Proof.
  intros out after. rewrite first_at.
  rewrite (checked_at at_zero (hashed 33 occupied) 0 at_zero ltac:(done) ltac:(done)).
  rewrite (advance_at 33 at_zero vacancy at_one ltac:(done)).
  apply (stop_at 33 _ _ (Some (Reuse 0))). done.
Qed.

Lemma retried_after_removal :
  effect_at (add_key model receiver 33) occupied (Returned tt) after_removal.
Proof. intros out after. by rewrite (publish_after occupied 33 _ _ stale_comparison). Qed.

Lemma removed_history :
  history after_removal = [Hash 33; EqualKeys 32 33; Release 32] /\
    members (table after_removal) = [33] /\ fill (table after_removal) = 1%Z.
Proof. repeat split; reflexivity. Qed.

Definition original := initial (unlinked (put (put empty 0 8) 1 32) 0) FillDummy.
Definition first_compare := hashed 33 original.
Definition nested := emit first_compare (EqualKeys 32 33).
Definition filled := compared first_compare.
Definition twice := compared filled.
Definition after_refill := published twice 33 (Unused 6).

(* The callback's write is itself a legal PySet_Add on the preexisting
   table. It consumes the first dummy and leaves the resident in place. *)
Lemma nested_addition :
  effect_at (add_key model receiver 8) nested (Returned tt) (compare 32 33 first_compare).
Proof.
  have Hlookup : effect_at (look 8) (hashed 8 nested)
      (Returned (Some (Reuse 0))) (hashed 8 nested).
  { intros out after. rewrite first_at.
    rewrite (advance_at 8 (begin 8 (hashed 8 nested)) (hashed 8 nested) at_one ltac:(done)).
    rewrite (advance_at 8 at_one (hashed 8 nested) at_six ltac:(done)).
    apply (stop_at 8 _ _ (Some (Reuse 0))). done. }
  intros out after. by rewrite (publish_at nested 8 _ Hlookup).
Qed.

Lemma filled_dummy :
  effect_at (look 33) first_compare (Returned (Some (Unused 6))) twice.
Proof.
  intros out after. rewrite first_at.
  rewrite (advance_at 33 at_zero first_compare at_one ltac:(done)).
  rewrite (checked_at at_one first_compare 1 at_six ltac:(done) ltac:(done)).
  rewrite (advance_at 33 at_six filled at_zero ltac:(done)).
  rewrite (advance_at 33 at_zero filled at_one_again ltac:(done)).
  rewrite (checked_at at_one_again filled 1 at_six_again ltac:(done) ltac:(done)).
  apply (stop_at 33 _ _ (Some (Unused 6))). done.
Qed.

Lemma retried_after_refill :
  effect_at (add_key model receiver 33) original (Returned tt) after_refill.
Proof. intros out after. by rewrite (publish_after original 33 _ _ filled_dummy). Qed.

Lemma refilled_history :
  history after_refill = [Hash 33; EqualKeys 32 33; Hash 8; Release 32; EqualKeys 32 33; Release 32] /\
    members (table after_refill) = [8;32;33] /\ fill (table after_refill) = 3%Z.
Proof. repeat split; reflexivity. Qed.
