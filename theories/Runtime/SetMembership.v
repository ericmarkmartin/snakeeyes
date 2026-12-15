From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace TemporaryKey Number Collections
  Mutation SetRemoval SetStorage LinearSet LinearSearch SetFactory SetFamily SetFold TupleSnapshot
  TupleSet.

Section Checked.
  Context {W O E : Type}.
  Variable collections : collection_model W O E.
  Variable tables : table_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation action := (ContainsKey SetTable).

  Definition allowed w x (_ : O) := table_allowed tables action w x.
  Definition callable frozen := ready allowed (set_call collections frozen).
  Definition membership frozen :=
    temporary_key (set_call collections frozen) (key_call tables action) release.

  Lemma find_failure x key w e last :
    effect_at (find_key tables SetTable x key) w (Raised e) last ->
    effect_at (key_call tables action x key) w (Raised e) last.
  Proof.
    intros Hfind out after. split.
    - intros Hrun. destruct Hrun as [u Hmiss|stored mid u Hhit _|err u Herror].
      + apply Hfind in Hmiss as [Hbad _]. discriminate.
      + apply Hfind in Hhit as [Hbad _]. discriminate.
      + by apply Hfind in Herror as [[= ->] ->].
    - intros [-> ->]. apply KeyError. by apply Hfind.
  Qed.

  (* Hashing or equality raises. The table can already be changed
     when the last reference to the temporary is released. *)
  Lemma lookup_failure frozen src key w x mid e last after :
    effect_at (set_call collections frozen src) w (Returned x) mid ->
    table_family tables SetTable mid x ->
    effect_at (find_key tables SetTable x key) mid (Raised e) last ->
    (forall final, release x (Some e) last final <-> final = after) ->
    callable frozen src key w /\ effect_at (membership frozen src key) w (Raised e) after.
  Proof.
    intros Hmake Hallowed Hfind Hrelease.
    exact (checked_at allowed (set_call collections frozen) (key_call tables action) release
      src key w x mid (Raised e) last after Hmake Hallowed (find_failure _ _ _ _ _ Hfind) Hrelease).
  Qed.
End Checked.

Section Tuples.
  Context `{Countable Id} {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variables target memory_error tuple_class negative : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation collections := (tuple_factory common classes target memory_error tuple_class base).
  Local Notation tables := (family classes common target negative memory_error).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Local Notation source w src := (source_items tuple_class (heap w) src).
  Local Notation action := (ContainsKey SetTable).
  Implicit Types (w : state) (src : option Id) (xs : list Id) (key : Id) (frozen : bool).

  Lemma contains_built w frozen xs key :
    effect_at (key_call tables action target key) (result w frozen xs)
      (Returned (bool_decide (key ∈ xs))) (result w frozen xs).
  Proof.
    intros out after.
    have Hvalid := proj1 (built_class common target classes w frozen xs).
    rewrite key_preserved (contains_at common target negative memory_error _ _ key Hvalid).
    by rewrite (bool_decide_ext _ _ (built_member common target classes w frozen xs key)).
  Qed.

  Lemma tuple_contains w frozen src xs key after :
    source w src = Some xs -> prepared classes target w ->
    (forall final, release target None (result w frozen xs) final <-> final = after) ->
    callable collections tables frozen src key w /\
    effect_at (membership collections tables release frozen src key) w
      (Returned (bool_decide (key ∈ xs))) after.
  Proof.
    intros Hsource Hgiven Hrelease.
    have Hmade := direct_at common classes target memory_error tuple_class base w frozen src xs Hsource Hgiven.
    have Hok := readable classes common target negative memory_error _ _ _
      (built_class common target classes w frozen xs).
    exact (checked_at (allowed tables) (set_call collections frozen) (key_call tables action)
      release src key w target (result w frozen xs) _ _ after
      Hmade Hok (contains_built w frozen xs key) Hrelease).
  Qed.
End Tuples.
