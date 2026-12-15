From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Collections ConsumeIterator IterableSet.
From SnakeEyes.Iris Require Import Contract Effects Keyed ObjectCall Methods Publication
  LengthConversion Collections ConsumeIterator Realization.
Require SnakeEyes.Iris.PopulateSet.

Section Factory.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : iterable_model W O E.
  Variable base : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold witness : O -> iProp Σ.
  Local Notation loan := (logical_handle hold).
  Local Notation factory := (iterable_factory m base).
  Local Notation stream := (consumer m).
  Local Notation result := (api_result O E).

  Definition argument := PopulateSet.argument hold witness.
  Definition eligible_spec := PopulateSet.eligible_spec (population m) base runtime witness.
  Definition allocation_spec := PopulateSet.allocation_spec (population m) runtime hold.
  Definition ready := PopulateSet.ready (population m) base.
  Definition tracking_spec := PopulateSet.tracking_spec (population m) base runtime hold.

  Variables (alloc : binding Σ bool result) (fill : binding Σ (O * O) (api_result unit E))
    (seal : binding Σ (bool * O) unit) (drop : binding Σ O unit).

  Definition construct := PopulateSet.construct alloc fill seal drop.

  Lemma run_construct frozen src w :
    eligible m base frozen src w ->
    allocation_spec alloc -∗
    consume_spec stream runtime hold (admitted m base) fill -∗
    tracking_spec seal -∗ drop_value_spec runtime hold (release_item stream) drop -∗
    hold src -∗ runtime w None -∗
    run_effect runtime (construct frozen) src (set_call factory frozen (Some src)) w
      (λ out _, hold src ∗ success_refs hold out).
  Proof.
    exact (PopulateSet.run_construct (population m) base runtime hold
      alloc fill seal drop frozen src w).
  Qed.

  Lemma implement_constructor {V} (denotes : V -> option O -> Prop)
      (owns : O -> O -> iProp Σ) publish frozen :
    eligible_spec frozen -∗ allocation_spec alloc -∗
    consume_spec stream runtime hold (admitted m base) fill -∗
    tracking_spec seal -∗ drop_value_spec runtime hold (release_item stream) drop -∗
    publication_spec runtime hold denotes owns publish -∗
    set_new_spec factory runtime argument frozen
      (owned_binding denotes owns (publish_binding (construct frozen) publish)).
  Proof.
    exact (PopulateSet.implement_constructor (population m) base runtime hold witness
      alloc fill seal drop denotes owns publish frozen).
  Qed.

  Lemma realize_construct frozen :
    realizable alloc -> realizable fill -> realizable seal -> realizable drop ->
    realizable (construct frozen).
  Proof.
    exact (PopulateSet.realize_construct alloc fill seal drop frozen).
  Qed.
End Factory.
