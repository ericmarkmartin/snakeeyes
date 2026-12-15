From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ConsumeIterator Collections.
Require SnakeEyes.Runtime.PopulateSet.

(* Allocate an untracked destination before dispatching on the source.
   A successful constructor tracks the destination after iterator release.
   Each failure path instead drops the temporary destination if present. *)
Record iterable_model (W O E : Type) := IterableModel {
  consumer : consume_protocol W O E;
  allocate : bool -> effect W O E;
  any_set : W -> O -> bool;
  track : bool -> O -> W -> W -> Prop
}.
Arguments IterableModel {W O E} _ _ _ _.
Arguments consumer {W O E} _.
Arguments allocate {W O E} _.
Arguments any_set {W O E} _.
Arguments track {W O E} _.

Section Factory.
  Context {W O E : Type}.
  Variable m : iterable_model W O E.
  Variable base : collection_model W O E.
  Definition population : PopulateSet.population_model W O E :=
    PopulateSet.PopulationModel
      (λ b w src, any_set m w src = false /\ exact_dict b w src = false)
      (consume (consumer m)) (release_item (consumer m)) (allocate m) (track m).

  Definition ordinary := PopulateSet.accepts population base.
  Definition eligible := PopulateSet.eligible population base.
  Definition admitted := PopulateSet.admitted population base.
  Definition sealed := PopulateSet.sealed population base.
  Definition finish := PopulateSet.finish population base.
  Definition build := PopulateSet.build population base.
  Definition select := PopulateSet.select population base.
  Definition iterable_factory := PopulateSet.population_factory population base.

  Local Notation alloc := (allocate m).
  Local Notation fill := (consume (consumer m)).
  Local Notation drop := (release_item (consumer m)).

  Lemma shape frozen src w x after :
    build frozen src w (Returned x) after ->
    exists xs, set_elements base frozen after x = Some xs.
  Proof. exact (PopulateSet.shape population base frozen src w x after). Qed.

  Lemma ordinary_call frozen src w out after :
    eligible frozen src w ->
    set_call iterable_factory frozen (Some src) w out after <-> build frozen src w out after.
  Proof. exact (PopulateSet.accepted_call population base frozen src w out after). Qed.

  Lemma fallback frozen src w out after :
    ~ eligible frozen src w ->
    set_call iterable_factory frozen (Some src) w out after <->
    set_call base frozen (Some src) w out after.
  Proof. exact (PopulateSet.fallback population base frozen src w out after). Qed.

  Lemma null_call frozen w out after :
    set_call iterable_factory frozen None w out after <-> set_call base frozen None w out after.
  Proof. exact (PopulateSet.null_call population base frozen w out after). Qed.

  Lemma alloc_error_at frozen src w e mid :
    effect_at (alloc frozen) w (Raised e) mid ->
    effect_at (set_call iterable_factory frozen (Some src)) w (Raised e) mid.
  Proof. exact (PopulateSet.alloc_error_at population base frozen src w e mid). Qed.

  Lemma fill_at frozen src w x mid out after :
    effect_at (alloc frozen) w (Returned x) mid -> ordinary mid src ->
    effect_at (finish frozen src x) mid out after ->
    effect_at (set_call iterable_factory frozen (Some src)) w out after.
  Proof. exact (PopulateSet.fill_at population base frozen src w x mid out after). Qed.

  Lemma failure_at frozen src w x mid e failed after :
    effect_at (alloc frozen) w (Returned x) mid -> ordinary mid src ->
    effect_at (fill x src) mid (Raised e) failed ->
    (forall last, drop x (Some e) failed last <-> last = after) ->
    effect_at (set_call iterable_factory frozen (Some src)) w (Raised e) after.
  Proof. exact (PopulateSet.failure_at population base frozen src w x mid e failed after). Qed.

  Lemma success_at frozen src w x mid done after :
    effect_at (alloc frozen) w (Returned x) mid -> ordinary mid src ->
    effect_at (fill x src) mid (Returned tt) done ->
    (forall last, sealed frozen x done last <-> last = after) ->
    effect_at (set_call iterable_factory frozen (Some src)) w (Returned x) after.
  Proof. exact (PopulateSet.success_at population base frozen src w x mid done after). Qed.
End Factory.
