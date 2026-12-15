From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.
From SnakeEyes.Runtime Require Import DictWalk CachedSet.

(* A read-only transfer profile supplies the keys and the hashes
   recorded by the source table. Updating another set leaves the
   source intact. No assumption connects the current hash function
   to the historical hash of a resident. *)
Record cache_view (Id : Type) `{Countable Id} := CacheView {
  read : set_world Id -> Id -> option (cache Id);
  transfer_live : forall w src xs,
    set_consistent w -> dict_consistent (mapping w) -> heap_closed (heap w) ->
    read w src = Some xs ->
    live (heap w) src /\ items_live (sequence_part (mapping w)) (fst <$> xs);
  transfer_stable : forall w x src h p, x <> src ->
    read (put_set w x h p) src = read w src
}.
Arguments cache_view _ {_ _}.
Arguments CacheView {Id _ _} _ _ _.
Arguments read {Id _ _} _.
Arguments transfer_live {Id _ _} _.
Arguments transfer_stable {Id _ _} _.

Section Sources.
  Context `{Countable Id}.
  Implicit Types (w : set_world Id) (src x : Id).

  (* Registered sets include both mutable and immutable instances
     and may include subclasses. PyAnySet_Check bypasses __iter__. *)
  Definition set_cache w src :=
    (λ p, saved (buckets p)) <$> stored_set w src.

  Definition any_set : cache_view Id.
  Proof.
    refine (CacheView set_cache _ _).
    - intros w src xs Hsets _ Hclosed Hread.
      rewrite /set_cache /stored_set in Hread.
      destruct (sets w !! src) as [[h p]|] eqn:Hs; last discriminate.
      injection Hread as <-. simpl. rewrite saved_keys.
      have Hobj := proj2 (proj2 (Hsets _ _ _ Hs)).
      split; [by eexists|by apply (set_keys_live w src h p)].
    - intros w x src h p Hne. by rewrite /set_cache /stored_set /= lookup_insert_ne.
  Defined.

  Lemma read_set w src h p :
    sets w !! src = Some (h,p) ->
    read any_set w src = Some (saved (buckets p)).
  Proof. intros Hs. by rewrite /any_set /= /set_cache /stored_set Hs. Qed.

  (* A dictionary has a separate key-to-hash view. The callback-free
     profile requires pairwise distinct cached hashes in this source.
     A colliding dictionary may call equality during set insertion. *)
  Variable dict_class : Id.
  Variable saved_in : Id -> Id -> Z.

  Definition annotated src (cells : DictWalk.cells Id) : cache Id :=
    (λ kv : Id * Id, (kv.1, saved_in src kv.1)) <$> live_entries cells.

  Definition collision_free src cells := NoDup (snd <$> annotated src cells).
  Global Instance decide_collision_free src cells : Decision (collision_free src cells).
  Proof. unfold collision_free. apply _. Defined.

  Definition dict_cache w src :=
    match dictionaries (mapping w) !! src with
    | Some (h,cells) =>
        if bool_decide (sequence_class h = dict_class /\ collision_free src cells)
        then Some (annotated src cells)
        else None
    | None => None
    end.

  Lemma annotation_keys src cells :
    fst <$> annotated src cells = fst <$> live_entries cells.
  Proof. by rewrite /annotated -list_fmap_compose. Qed.

  Definition exact_dictionary : cache_view Id.
  Proof.
    refine (CacheView dict_cache _ _).
    - intros w src xs _ Hdict Hclosed Hread. rewrite /dict_cache in Hread.
      destruct (dictionaries (mapping w) !! src) as [[h cells]|] eqn:Hd; last discriminate.
      case_bool_decide; last discriminate. injection Hread as <-. rewrite annotation_keys.
      have Hobj := proj2 (Hdict _ _ _ Hd). split; first by eexists.
      intros key Hin. apply list_elem_of_fmap in Hin as ([x y] & -> & Hxy).
      exact (dictionary_refs_live _ _ _ _ Hclosed Hobj _ (proj1 (pair_in_refs _ _ _ Hxy))).
    - by intros w x src h p Hne.
  Defined.

  Lemma read_dictionary w src h cells :
    dictionaries (mapping w) !! src = Some (h,cells) ->
    sequence_class h = dict_class -> collision_free src cells ->
    read exact_dictionary w src = Some (annotated src cells).
  Proof.
    intros Hd Hc Hsafe. rewrite /exact_dictionary /= /dict_cache Hd.
    by rewrite bool_decide_true.
  Qed.

  Lemma skip_dictionary w src h cells :
    dictionaries (mapping w) !! src = Some (h,cells) ->
    (sequence_class h <> dict_class \/ ~ collision_free src cells) ->
    read exact_dictionary w src = None.
  Proof.
    intros Hd Hbad. rewrite /exact_dictionary /= /dict_cache Hd.
    have Hnot : ~(sequence_class h = dict_class /\ collision_free src cells) by tauto.
    by rewrite (bool_decide_false _ Hnot).
  Qed.
End Sources.
