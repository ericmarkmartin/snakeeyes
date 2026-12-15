From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Length ContainerSize
  Mutation SetRemoval SetStorage SetResident LinearSet LinearSearch LinearAdd LinearRemoval KeyedSize.
Require SnakeEyes.Runtime.GraphTuple.

Section Count.
  Context `{Countable Id}.
  Variable maximum : Z.
  Implicit Types (w : set_world Id) (x key : Id).

  (* Read the number of live keys. Tombstones occupy physical buckets
     but contribute nothing to PySet_Size. *)
  Definition cardinal w x := Z.of_nat (length (members (table w x))).
  Definition count w x := stored_keys w x ≫= GraphTuple.checked_count maximum.
  Definition sizes : container_view (set_world Id) Id maximum :=
    λ kind, match kind with SetEntries => count | _ => λ _ _, None end.

  Lemma stored_members w x : registered w x -> stored_keys w x = Some (members (table w x)).
  Proof.
    intros [[header p] Hx].
    by rewrite /stored_keys /stored_set Hx /table (known_current _ _ _ _ Hx).
  Qed.

  Lemma count_complete w x :
    registered w x -> (cardinal w x <= maximum)%Z ->
    exists n, count w x = Some n /\ length_Z n = cardinal w x.
  Proof.
    intros Hx Hbound. rewrite /count (stored_members _ _ Hx) /= /GraphTuple.checked_count.
    unfold cardinal in Hbound. destruct (decide _); last lia. by eexists.
  Qed.

  Lemma count_exact w x n :
    registered w x -> count w x = Some n -> length_Z n = cardinal w x.
  Proof.
    intros Hx. rewrite /count (stored_members _ _ Hx) /= /GraphTuple.checked_count.
    destruct (decide _); last discriminate. by intros [= <-].
  Qed.

  Context {limit : Z}.
  Variable common : hash_value limit.
  Variables target negative exc : Id.
  Local Notation m := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation hit w x key := (bool_decide (key ∈ members (table w x))).

  Definition add_count w x key :=
    (if hit w x key then cardinal w x else cardinal w x + 1)%Z.
  Definition discard_count w x key :=
    (if hit w x key then cardinal w x - 1 else cardinal w x)%Z.

  Lemma count_inserted w x key :
    good w x -> cardinal (inserted common w x key) x = add_count w x key.
  Proof.
    intros Hgood. have [_ Hmembers] := inserted_members _ _ _ _ key Hgood.
    unfold add_count. destruct (hit w x key); first by rewrite Hmembers.
    rewrite /cardinal -Hmembers /=. lia.
  Qed.

  Lemma count_discarded w x key :
    good w x -> cardinal (discarded w x key) x = discard_count w x key.
  Proof.
    intros Hgood. unfold discard_count. case_bool_decide as Hin.
    - have [_ [Hreg [xs Hprefix]]] := Hgood.
      destruct (locate_member _ _ _ _ Hprefix Hin) as (i & Hindex & Hread).
      have [_ [Hperm _]] := unlink_valid _ _ _ _ _ Hprefix Hread.
      rewrite /discarded Hindex /cardinal -Hperm.
      rewrite /removed /table (written _ _ _ Hreg) /=. lia.
    - by rewrite /discarded (absent_location _ _ _ _ _ Hgood Hin).
  Qed.

  Lemma count_removed w x i key :
    good w x -> next (table w x) (cursor w x) = Some (i,key) ->
    cardinal (removed w x i (i + 1)) x = (cardinal w x - 1)%Z.
  Proof.
    intros [_ [Hreg [xs Hprefix]]] Hpick.
    have [_ [Hperm _]] := unlink_valid _ _ _ _ _ Hprefix (next_member _ _ _ _ Hpick).
    rewrite /cardinal -Hperm /removed /table (written _ _ _ Hreg) /=. lia.
  Qed.

  Lemma add_measure w x key :
    good w x -> (add_count w x key <= maximum)%Z ->
    measurable sizes SetEntries (add_key m) x key w /\
    exists n, length_Z n = add_count w x key /\
      effect_at (measure sizes SetEntries (add_key m) x key) w
        (Returned n) (inserted common w x key).
  Proof.
    intros Hgood Hbound. have [Hvalid _] := inserted_members _ _ _ _ key Hgood.
    rewrite -(count_inserted _ _ _ Hgood) in Hbound.
    destruct (count_complete _ _ (proj1 (proj2 Hvalid)) Hbound) as (n & Hcount & Hn).
    have [Hview Hexact] := measure_at sizes SetEntries (add_key m) x key w tt _ n
      (insert_at common target negative exc w x key Hgood) Hcount.
    split; first done. exists n. split; last done. by rewrite Hn count_inserted.
  Qed.

  Lemma discard_measure w x key :
    good w x -> (cardinal w x <= maximum)%Z ->
    measurable sizes SetEntries (key_call m DiscardKey) x key w /\
    exists n, length_Z n = discard_count w x key /\
      effect_at (measure sizes SetEntries (key_call m DiscardKey) x key) w
        (Returned n) (discarded w x key).
  Proof.
    intros Hgood Hbound. have [Hvalid _] := discard_valid _ _ _ _ key Hgood.
    have Hbound' : (cardinal (discarded w x key) x <= maximum)%Z.
    { rewrite (count_discarded _ _ key Hgood) /discard_count. case_bool_decide; lia. }
    destruct (count_complete _ _ (proj1 (proj2 Hvalid)) Hbound') as (n & Hcount & Hn).
    have [Hview Hexact] := measure_at sizes SetEntries (key_call m DiscardKey) x key w _ _ n
      (discard_at common target negative exc w x key Hgood) Hcount.
    split; first done. exists n. split; last done. by rewrite Hn count_discarded.
  Qed.
End Count.
