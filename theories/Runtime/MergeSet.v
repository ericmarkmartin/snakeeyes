From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.
From SnakeEyes.Runtime Require Import DictWalk CachedSet.
From SnakeEyes.Runtime Require Import Collections SetFamily CachedSource.

Section Transfer.
  Context `{Countable Id}.
  Variable view : cache_view Id.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Local Notation empty := (factory classes target memory_error base).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (src : Id) (xs : cache Id) (frozen : bool).

  Definition install w frozen xs :=
    put_set w target (header classes frozen) (unpack xs).
  Definition copied w frozen xs := install (created w frozen) frozen xs.

  Lemma copied_at w frozen xs :
    sets (copied w frozen xs) !! target = Some (header classes frozen,unpack xs).
  Proof. apply updated_set. Qed.

  Lemma copied_class w frozen xs :
    classified classes frozen (copied w frozen xs) target.
  Proof. exists (header classes frozen),(unpack xs). split; [apply copied_at|done]. Qed.

  Lemma copied_table w frozen xs :
    table (copied w frozen xs) target = compact xs.
  Proof. by rewrite /table (known_current _ _ _ _ (copied_at w frozen xs)). Qed.

  Lemma copied_elements w frozen xs :
    elements classes frozen (copied w frozen xs) target = Some (fst <$> xs).
  Proof.
    rewrite /elements copied_at bool_decide_true; first done. by rewrite unpack_values.
  Qed.

  Lemma copied_source w frozen src xs :
    target <> src ->
    read view (copied w frozen xs) src = read view w src.
  Proof.
    intros Hne. rewrite /copied /install /allocate.
    by rewrite !transfer_stable.
  Qed.

  Lemma copied_hashes w frozen xs :
    saved (table (copied w frozen xs) target) = xs.
  Proof. rewrite copied_table. apply unpack_saved. Qed.

  Lemma copied_cursor w frozen xs :
    cursor (copied w frozen xs) target = 0%Z.
  Proof. by rewrite /cursor (known_current _ _ _ _ (copied_at w frozen xs)). Qed.

  Lemma copied_valid w frozen xs {limit} (common : hash_value limit) :
    uniform common xs -> NoDup (fst <$> xs) ->
    accepted classes common target frozen (copied w frozen xs) target.
  Proof.
    intros Hhash Hkeys. split; last apply copied_class.
    exact (valid_target common target _ _ _ _ (copied_at w frozen xs)
      (compact_prefix common xs Hhash Hkeys)).
  Qed.

  Lemma copied_prefix w frozen src slots {limit} (common : hash_value limit) :
    valid_prefix common (table w src) slots ->
    accepted classes common target frozen (copied w frozen (saved (table w src))) target.
  Proof.
    intros Hvalid. apply copied_valid.
    - eapply prefix_uniform; exact Hvalid.
    - rewrite saved_keys. exact (layout_members _ _ _ Hvalid).
  Qed.

  (* The reservation includes enough space for a compact table. A
     successful transfer never consults the current hash or equality. *)
  Definition direct frozen xs :=
    chain (set_call empty frozen None)
      (λ x mid out after, out = Returned x /\ after = install mid frozen xs).

  Definition lookup_source frozen input : effect state Id Id :=
    λ w, match input with
    | None => build_set empty frozen None w
    | Some src => match read view w src with
      | Some xs => direct frozen xs w
      | None => build_set base frozen (Some src) w
      end
    end.

  Definition merge_factory : collection_model state Id Id := {|
    arrays := arrays empty; entries := entries empty; exact_dict := exact_dict empty;
    exact_array := exact_array empty; materialize := materialize empty;
    new_dict := new_dict empty; detach := detach empty; drop_entries := drop_entries empty;
    build_set := lookup_source; set_elements := set_elements empty
  |}.

  Lemma merge_at w frozen src xs :
    read view w src = Some xs -> prepared classes target w ->
    effect_at (set_call merge_factory frozen (Some src)) w
      (Returned target) (copied w frozen xs).
  Proof.
    intros Hread Hgiven out after.
    rewrite /set_call /build_set /merge_factory /lookup_source Hread.
    rewrite /direct (chain_at _ _ _ _ _ (create_at classes target memory_error base _ frozen Hgiven)).
    split; first by intros [Hout _].
    intros [-> ->]. split; first done. exists (fst <$> xs).
    split; [apply copied_elements|discriminate].
  Qed.

  Lemma merge_exhausted w frozen src xs :
    read view w src = Some xs -> ~fresh target w ->
    effect_at (set_call merge_factory frozen (Some src)) w (Raised memory_error) w.
  Proof.
    intros Hread Hused out after.
    rewrite /set_call /build_set /merge_factory /lookup_source Hread.
    rewrite /direct (chain_error_at _ _ _ _ _
      (exhausted_at classes target memory_error base _ frozen Hused)).
    split; [by intros [Hout _]|by intros [-> ->]].
  Qed.
End Transfer.
