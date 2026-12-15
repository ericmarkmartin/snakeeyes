From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop OnError Number
  HashInteger Calls ComparisonTrace Mutation ProbeOrder HashProbe SetInsertion SetAdd SetRemoval
  SetLayout SetGrowth.

Definition at_slot w i := updated w (unlinked (table w) i) (i+1)%Z.
Definition reset w := updated w empty (cursor w).
Fixpoint retired (items : list nat) (w : state) :=
  match items with [] => w | key :: rest => retired rest (release key w) end.
Definition cleared w := retired (members (table w)) (reset w).

Lemma released items w after :
  release_all (release_key probes) items None w after <-> after = retired items w.
Proof.
  revert w. induction items as [|key rest IH]; first done.
  intros w. split.
  - intros (mid & -> & Htail). by apply IH.
  - intros ->. exists (release key w). split; first done. by apply IH.
Qed.

Lemma reset_exact w after :
  detach probes removal receiver w after <-> after = reset w.
Proof. split; [by intros [-> _]|by intros ->]. Qed.

Lemma clear_exact w after :
  empty_set model receiver w after <-> after = cleared w.
Proof.
  split.
  - intros (mid & Hreset & Hrelease). apply reset_exact in Hreset as ->. by apply released.
  - intros ->. exists (reset w). split; [by apply reset_exact|by apply released].
Qed.

Lemma pop_at w i key :
  selected probes removal w receiver = Some (i,key) ->
  effect_at (pop_key model receiver) w (Returned key) (at_slot w i).
Proof.
  intros Hselected out after. rewrite /model /= /pop Hselected.
  split; [by intros [-> [-> _]]|by intros [-> ->]].
Qed.

Lemma pop_empty w :
  selected probes removal w receiver = None ->
  effect_at (pop_key model receiver) w (Raised EmptySet) (emit w Missing).
Proof.
  intros Hselected out after. rewrite /model /= /pop Hselected.
  split; [by intros (e & -> & -> & ->)|by intros [-> ->]; exists EmptySet].
Qed.

Definition once := at_slot reused 1.
Definition twice := at_slot once 6.
Definition wrapped := updated twice (put (table twice) 2 2) (cursor twice).

Lemma first_pop :
  effect_at (pop_key model receiver) reused (Returned 24) once.
Proof. apply (pop_at _ 1); reflexivity. Qed.

Lemma second_pop :
  effect_at (pop_key model receiver) once (Returned 16) twice.
Proof. apply (pop_at _ 6); reflexivity. Qed.

Lemma empty_pop :
  effect_at (pop_key model receiver) twice (Raised EmptySet) (emit twice Missing).
Proof. apply pop_empty; reflexivity. Qed.

Lemma wrapped_pop :
  effect_at (pop_key model receiver) wrapped (Returned 2) (at_slot wrapped 2).
Proof. apply (pop_at _ 2); reflexivity. Qed.

Lemma cursor_progress :
  cursor once = 2%Z /\ cursor twice = 7%Z /\ members (table twice) = [] /\
    cursor (at_slot wrapped 2) = 3%Z /\ history twice = [Hash 24].
Proof. repeat split; reflexivity. Qed.

Definition original s := initial (put (put empty 1 1) 6 6) s.
Definition retired_first := emit (reset (original Refill)) (Release 1).

(* The first retired key's release inserts a new key into the now
   empty table. The next release still comes from the original list. *)
Lemma finalizer_adds :
  effect_at (add_key model receiver 5) retired_first
    (Returned tt) (release 1 (reset (original Refill))).
Proof.
  have Hlook : effect_at (look 5) (hashed 5 retired_first)
      (Returned (Some (Unused 5))) (hashed 5 retired_first).
  { intros out after. rewrite first_at. apply (stop_at 5 _ _ (Some (Unused 5))). done. }
  intros out after. by rewrite (publish_at retired_first 5 _ Hlook).
Qed.

Lemma release_order :
  history (cleared (original Refill)) = [Release 1;Hash 5;Release 6] /\
  members (table (cleared (original Refill))) = [5] /\
  members (table (cleared (original Ordinary))) = [].
Proof. repeat split; reflexivity. Qed.

Lemma pop_replacement :
  effect_at (pop_key model receiver) (cleared (original Refill))
    (Returned 5) (at_slot (cleared (original Refill)) 5).
Proof. apply (pop_at _ 5); reflexivity. Qed.

Lemma pop_no_replacement :
  effect_at (pop_key model receiver) (cleared (original Ordinary))
    (Raised EmptySet) (emit (cleared (original Ordinary)) Missing).
Proof. apply pop_empty; reflexivity. Qed.
