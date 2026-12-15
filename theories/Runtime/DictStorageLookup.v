From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Number Dictionary
  Mutation SequenceStorage DictWalk DictStorage HashProbe TableLookup ProbeStorage
  IdentityTable DictStorageUpdate DictTake.

Section Lookup.
  Context `{Countable Id} {maximum : Z}.
  Variable target exc : Id.
  Variable common : hash_value maximum.
  Local Notation state := (dictionary_world Id).
  Local Notation search := (direct exc common).
  Local Notation eligible := (allowed target).
  Local Notation mutation := (writes target exc common).
  Implicit Types (w : state) (x key v : Id).

  Definition family : table_model state Id Id := {|
    table_family := λ kind, match kind with Dictionary => eligible | SetTable => λ _ _, False end;
    mutable_set := λ _ _, False;
    find_key := λ _ _ _ _ _ _, False;
    remove_key := λ _ _ _ _, False;
    add_key := λ _ _ _ _ _, False;
    empty_set := λ _ _ _, False;
    pop_key := λ _ _ _ _, False
  |}.

  Definition no_failure (_ : Id) (_ _ : state) := False.
  Definition dictionary_reads :=
    probed_dictionary search family (λ _, false) no_failure no_failure.
  Definition tables := probed_tables search family.
  Definition value_at w x key := option_map snd (search_rows w x key).
  Definition has_key w x key := match value_at w x key with Some _ => true | None => false end.

  Lemma value_exact w x key :
    effect_at (lookup_value dictionary_reads x key) w (Returned (value_at w x key)) w.
  Proof. by apply projected_at, table_at. Qed.

  Lemma get_exact policy w x key :
    effect_at (dict_get dictionary_reads policy x key) w (Returned (value_at w x key)) w.
  Proof.
    intros out after. split.
    - intros Hget. destruct Hget as [item last Hgood|e last _ Hbad|e mid last _ Hbad _].
      + by apply value_exact in Hgood.
      + apply value_exact in Hbad as [He _]. discriminate.
      + apply value_exact in Hbad as [He _]. discriminate.
    - intros [-> ->]. apply FoundOrAbsent. by apply value_exact.
  Qed.

  Lemma contains_at w x key :
    effect_at (key_call tables (ContainsKey Dictionary) x key) w (Returned (has_key w x key)) w.
  Proof.
    intros out after. rewrite contains_exact /contains.
    rewrite (chain_at _ _ _ _ _ (projected_at search Dictionary fst x key _ _ _
       (table_at exc common w x key))).
    by rewrite /has_key /value_at; destruct (search_rows w x key).
  Qed.

  Lemma active_value w x v :
    heap_closed (sequence_heap (sequence_part w)) -> dict_consistent w ->
    (exists k, active_pair (contents search Dictionary w x) (k,v)) ->
    live (sequence_heap (sequence_part w)) v.
  Proof.
    intros Hclosed Hdict (k & Hactive).
    change (active_pair (layout common (slots w x)) (k,v)) in Hactive.
    apply active_entries in Hactive.
    rewrite /slots /stored_cells in Hactive.
    destruct (dictionaries w !! x) as [[header xs]|] eqn:Hx; last by inversion Hactive.
    have Hlive := dictionary_refs_live w x header xs Hclosed (proj2 (Hdict _ _ _ Hx)).
    apply Hlive. exact (proj2 (pair_in_refs xs k v Hactive)).
  Qed.

  Lemma valid_after_lookup w x key :
    eligible w x -> deletable dictionary_reads mutation x key w.
  Proof.
    intros Hvalid v mid Hget. by apply value_exact in Hget as [_ ->].
  Qed.

  Definition deferred_release (_ : Id) (_ : option Id) (before after : state) := after = before.
  Definition extract := take_item dictionary_reads mutation deferred_release.

  Lemma extract_exact w x key :
    effect_at (extract x key) w (Returned (value_at w x key)) (result_world w x key None).
  Proof.
    intros out after. rewrite /extract /take_item (chain_at _ _ _ _ _ (value_exact w x key)).
    rewrite /value_at. destruct (search_rows w x key) as [[resident v]|] eqn:Hlookup.
    - have Hdel := write_exact target exc common w x key None.
      rewrite /response Hlookup in Hdel.
      rewrite /deliver /=. destruct out as [item|e].
      + rewrite /OnError.on_error (chain_at _ _ _ _ _ Hdel). done.
      + rewrite /OnError.on_error. split; last by intros [He _]; discriminate.
        intros (mid & Hrun & _). rewrite (chain_at _ _ _ _ _ Hdel) in Hrun.
        destruct Hrun as [He _]. discriminate.
    - by rewrite /result_world Hlookup.
  Qed.

  Lemma extracted_absent w x key out after :
    eligible w x -> extract x key w out after ->
    out = Returned (value_at w x key) /\ eligible after x /\ value_at after x key = None.
  Proof.
    intros Hvalid Hrun. apply extract_exact in Hrun as [-> ->].
    split; first done. split; first by apply result_valid.
    by rewrite /value_at (result_read target _ _ key None Hvalid).
  Qed.
End Lookup.
