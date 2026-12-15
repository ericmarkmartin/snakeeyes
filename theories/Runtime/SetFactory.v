From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number Indexed Collections
  SequenceStorage DictStorage SetRemoval SetStorage SetPrefix LinearSet.

(* A bounded allocator models one new empty set per reservation.
   The distinction between mutable and immutable is recorded in the
   ordinary object's class, independently of its current cardinality. *)
Record set_classes (Id : Type) := SetClasses {
  mutable_class : Id;
  frozen_class : Id;
  classes_differ : mutable_class <> frozen_class
}.
Arguments SetClasses {Id} _ _ _.
Arguments mutable_class {Id} _.
Arguments frozen_class {Id} _.
Arguments classes_differ {Id} _.

Section Factory.
  Context `{Countable Id}.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation state := (set_world Id).
  Implicit Types (w : state) (frozen : bool) (x : Id).

  Definition class_for frozen :=
    if frozen then frozen_class classes else mutable_class classes.
  Definition header frozen := SequenceHeader (class_for frozen) ∅ [].
  Definition heap w := sequence_heap (sequence_part (mapping w)).
  Definition fresh w := heap w !! target = None.
  Global Instance decide_fresh w : Decision (fresh w).
  Proof. unfold fresh. apply _. Defined.
  Definition prepared w := fresh w /\ forall frozen, is_class (heap w) (class_for frozen).
  Definition allocate w frozen := put_set w target (header frozen) fresh_set.
  Definition classified frozen w x :=
    exists h p, sets w !! x = Some (h,p) /\ sequence_class h = class_for frozen.
  Definition elements frozen w x :=
    match sets w !! x with
    | Some (h,p) => if bool_decide (sequence_class h = class_for frozen)
                    then Some (values p) else None
    | None => None
    end.

  Lemma classification_unique w x a b :
    classified a w x -> classified b w x -> a = b.
  Proof.
    intros (ha & pa & Hfirst & Ha) (hb & pb & Hsecond & Hb).
    rewrite Hfirst in Hsecond. injection Hsecond as <- <-.
    have Hne := classes_differ classes. destruct a, b; unfold class_for in *; congruence.
  Qed.

  Lemma classified_elements w x frozen :
    classified frozen w x -> elements frozen w x = Some (members (table w x)).
  Proof.
    intros (h & p & Hx & Hclass).
    by rewrite /elements Hx (bool_decide_true _ Hclass) /table (known_current _ _ _ _ Hx).
  Qed.

  Lemma allocated_class w frozen : classified frozen (allocate w frozen) target.
  Proof.
    exists (header frozen),fresh_set. split; [apply updated_set|done].
  Qed.

  Lemma allocated_elements w frozen : elements frozen (allocate w frozen) target = Some [].
  Proof.
    rewrite /elements /allocate updated_set. by rewrite bool_decide_true.
  Qed.

  Lemma allocated_valid w frozen {maximum} (common : hash_value maximum) :
    valid common target (allocate w frozen) target.
  Proof.
    apply (valid_target _ _ _ (header frozen) fresh_set []).
    - apply updated_set.
    - apply empty_prefix.
  Qed.

  Lemma allocated_used w frozen : ~fresh (allocate w frozen).
  Proof. by rewrite /fresh /heap /allocate /= lookup_insert_eq. Qed.

  (* Other collection operations retain the caller's model. Iterable
     construction is delegated. Only the NULL-input branch is realized
     by the bounded allocator below. *)
  Variable base : collection_model state Id Id.

  Definition construct frozen (src : option Id) : effect state Id Id :=
    match src with
    | Some x => build_set base frozen (Some x)
    | None => λ w out after,
        if bool_decide (fresh w) then
          is_class (heap w) (class_for frozen) /\
            out = Returned target /\ after = allocate w frozen
        else out = Raised memory_error /\ after = w
    end.

  Definition factory : collection_model state Id Id := {|
    arrays := arrays base;
    entries := entries base;
    exact_dict := exact_dict base;
    exact_array := exact_array base;
    materialize := materialize base;
    new_dict := new_dict base;
    Collections.detach := Collections.detach base;
    drop_entries := drop_entries base;
    build_set := construct;
    set_elements := elements
  |}.

  Lemma create_at w frozen : prepared w ->
    effect_at (set_call factory frozen None) w (Returned target) (allocate w frozen).
  Proof.
    intros [Hfree Hclasses] out after.
    rewrite /set_call /= /construct. case_bool_decide; last contradiction.
    split.
    - by intros [[_ Hrun] _].
    - intros [-> ->]. split; first by split; [apply Hclasses|].
      exists []. split; [apply allocated_elements|done].
  Qed.

  Lemma exhausted_at w frozen : ~fresh w ->
    effect_at (set_call factory frozen None) w (Raised memory_error) w.
  Proof.
    intros Hused out after. rewrite /set_call /= /construct. case_bool_decide; first contradiction.
    split; [by intros [Hrun _]|by intros [-> ->]].
  Qed.
End Factory.
