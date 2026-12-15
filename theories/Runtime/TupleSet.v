From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage SetRemoval SetStorage SetPrefix LinearSet LinearAdd SetFactory SetFamily FactoryCount.
From SnakeEyes.Runtime Require Import Collections SetFold TupleSnapshot.

Section Construct.
  Context `{Countable Id} {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variable target memory_error tuple_class : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Local Notation empty := (factory classes target memory_error base).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Implicit Types (w : state) (src : option Id) (frozen : bool) (xs : list Id).

  Definition direct frozen xs : effect state Id Id :=
    chain (set_call empty frozen None)
      (λ x mid out after, out = Returned x /\ after = populate common x mid xs).

  Definition collect_source frozen src : effect state Id Id :=
    λ w, match source_items tuple_class (heap w) src with
    | Some xs => direct frozen xs w
    | None => build_set base frozen src w
    end.

  Definition tuple_factory : collection_model state Id Id := {|
    arrays := arrays empty;
    entries := entries empty;
    exact_dict := exact_dict empty;
    exact_array := exact_array empty;
    materialize := materialize empty;
    new_dict := new_dict empty;
    Collections.detach := Collections.detach empty;
    drop_entries := drop_entries empty;
    build_set := collect_source;
    set_elements := set_elements empty
  |}.

  Lemma direct_at w frozen src xs :
    source_items tuple_class (heap w) src = Some xs ->
    prepared classes target w ->
    effect_at (set_call tuple_factory frozen src) w (Returned target) (result w frozen xs).
  Proof.
    intros Hread Hgiven out after. rewrite /set_call /build_set /tuple_factory /collect_source Hread.
    rewrite /direct (chain_at _ _ _ _ _ (create_at classes target memory_error base w frozen Hgiven)).
    split.
    - by intros [Hrun _].
    - intros [-> ->]. split; first done.
      destruct (built_elements common target classes w frozen xs) as (ys & Hys & _).
      exists ys. split; first done. intros ->. injection Hread as <-.
      change (elements classes frozen (allocate classes target w frozen) target = Some ys) in Hys.
      by rewrite allocated_elements in Hys; injection Hys.
  Qed.

  Lemma direct_exhausted w frozen src xs :
    source_items tuple_class (heap w) src = Some xs ->
    ~ fresh target w ->
    effect_at (set_call tuple_factory frozen src) w (Raised memory_error) w.
  Proof.
    intros Hread Hused out after. rewrite /set_call /build_set /tuple_factory /collect_source Hread.
    rewrite /direct (chain_error_at _ _ _ _ _ (exhausted_at classes target memory_error base w frozen Hused)).
    split; [by intros [Hrun _]|by intros [-> ->]].
  Qed.

  Lemma source_preserved w frozen src xs (ys : list Id) :
    source_items tuple_class (heap w) src = Some xs ->
    fresh target w ->
    source_items tuple_class (heap (result w frozen ys)) src = Some xs.
  Proof.
    intros Hread Hfree. destruct src as [x|]; last done.
    apply source_exact in Hread as (d & Hd & Hclass & Hkind).
    have Hne : target <> x.
    { intros <-. unfold object_at in Hd. by rewrite Hfree in Hd. }
    apply source_exact. exists d.
    by rewrite /object_at (proj2 (built_placed common target classes w frozen ys) x Hne).
  Qed.
End Construct.
