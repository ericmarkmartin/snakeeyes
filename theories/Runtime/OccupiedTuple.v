From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Construction
  SequenceStorage SequenceProducts.

Section Replace.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Local Notation arrays := (storage_arrays effects).
  Local Notation build := (storage_construction effects).
  Local Notation hdr := (fresh_header effects TuplePayload).
  Local Notation phase xs := (PrivateSlots TuplePayload (Some <$> xs)).
  Implicit Types (w after : sequence_world Id) (x old y : Id) (xs ys : list Id) (i : Z).

  (* Private builders can already have fully populated storage. Replace
     one occupied cell without exposing an intermediate empty cell. *)
  Definition complete w x xs := put_payload w x hdr (phase xs).

  Lemma slot_at xs i old :
    at_index xs i = Some old -> at_index (Some <$> xs) i = Some (Some old).
  Proof.
    unfold at_index. destruct (i <? 0)%Z; first discriminate.
    intros Hread. by rewrite nth_error_map Hread.
  Qed.

  Lemma replace_full xs i y :
    replace_at (Some <$> xs) i (Some y) = Some <$> replace_at xs i y.
  Proof. by rewrite /replace_at fmap_app fmap_take fmap_cons fmap_drop. Qed.

  Lemma complete_row w x xs :
    payloads (complete w x xs) !! x = Some (hdr, phase xs).
  Proof. by rewrite /complete /put_payload /= lookup_insert_eq. Qed.

  Lemma installed w x xs i old y :
    at_index xs i = Some old ->
    let ys := replace_at xs i y in
    let mid := complete w x ys in
    contents arrays TuplePayload mid x = Some ys /\
      effect_at (λ u, array_read arrays ys u i) mid (Returned y) mid.
  Proof.
    intros Hread ys mid. split; first by eapply ready_contents; apply complete_row.
    have Hhit : at_index ys i = Some y by eapply replacement_visible.
    intros out last. split.
    - intros Hstep. inversion Hstep; subst; split; congruence.
    - intros [-> ->]. by apply ReadHit.
  Qed.

  Lemma same_domain w x xs ys y :
    live (sequence_heap (complete w x ys)) y -> live (sequence_heap (complete w x xs)) y.
  Proof.
    intros [d Hd]. destruct (decide (x = y)) as [->|Hne].
    - eexists. by rewrite /object_at /complete /put_payload /= lookup_insert_eq.
    - exists d. move: Hd. by rewrite /object_at /complete /put_payload /= !lookup_insert_ne.
  Qed.

  Lemma commit_then_drop w x xs i old y after :
    at_index xs i = Some old ->
    let ys := replace_at xs i y in
    let before := complete w x xs in
    let mid := complete w x ys in
    items_live mid ys -> on_item_release effects old mid after ->
    fill build TuplePayload x (Some <$> xs) i y before (Some <$> ys) (Returned tt) after.
  Proof.
    intros Hhit ys before mid Hlive Hdrop.
    have Hslots : slots_live before (replace_at (Some <$> xs) i (Some y)).
    { rewrite replace_full full_slots_live. intros z Hz.
      exact (same_domain w x xs ys z (Hlive z Hz)). }
    have Hfill := install_before_release effects before x hdr TuplePayload _ i _ y
      (complete_row w x xs) (slot_at _ _ _ Hhit) Hslots after.
    rewrite replace_full /before /complete put_again in Hfill.
    by apply Hfill.
  Qed.

  (* Conversely the existing construction contract forces exactly this
     visible intermediate world, even if release subsequently mutates it. *)
  Lemma displacement w x xs i old y updated out after :
    at_index xs i = Some old ->
    fill build TuplePayload x (Some <$> xs) i y (complete w x xs) updated out after ->
    let ys := replace_at xs i y in
    let mid := complete w x ys in
    updated = (Some <$> ys) /\ out = Returned tt /\
      contents arrays TuplePayload mid x = Some ys /\ at_index ys i = Some y /\
      on_item_release effects old mid after.
  Proof.
    intros Hhit Hstep ys mid.
    have Hslot := slot_at _ _ _ Hhit.
    inversion Hstep as [prior stage final Hread (h & slots & Hprev & _ & _ & Hstage) Hdrop|];
      subst; last congruence.
    rewrite Hslot in Hread. injection Hread as <-.
    rewrite complete_row in Hprev. injection Hprev as <- <-.
    rewrite !replace_full /complete put_again in Hdrop *.
    repeat split; try done.
    - by eapply ready_contents; apply complete_row.
    - by eapply replacement_visible.
  Qed.
End Replace.
