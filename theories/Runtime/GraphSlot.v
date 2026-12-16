From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Slices GraphTuple
  SequenceStorage SequenceProducts SequenceDispatch SequenceSplice GraphCollection GraphCollectionAPI
  GraphIndex GraphList.

Section Change.
  Context {Id : Type}.
  Implicit Types (xs : list Id) (y : Id) (v : option Id) (i : Z).

  Definition replacement v := match v with Some y => [y] | None => [] end.
  Definition changed xs i v := splice xs i (i+1) (replacement v).

  Lemma bounds xs i y :
    at_index xs i = Some y ->
    low xs i = Z.to_nat i /\ high xs i (i+1) = S (Z.to_nat i).
  Proof.
    rewrite /at_index. destruct (i <? 0)%Z eqn:Hi; first discriminate.
    intros Hy. apply Z.ltb_ge in Hi.
    have Hbound : Z.to_nat i < length xs by apply nth_error_Some; congruence.
    rewrite /low /high /low. lia.
  Qed.

  Lemma retired_one xs i y :
    at_index xs i = Some y -> segment xs i (i+1) = [y].
  Proof.
    intros Hy. destruct (bounds xs i y Hy) as [Hlow Hhigh].
    rewrite /segment Hlow Hhigh Nat.sub_succ_l // Nat.sub_diag.
    unfold at_index in Hy. destruct (i <? 0)%Z; first discriminate.
    generalize (Z.to_nat i) Hy. clear. intros n.
    induction n as [|n IH] in xs |- *; destruct xs as [|x xs]; try discriminate.
    - by intros [= <-].
    - apply IH.
  Qed.

  Lemma replace_one xs i y old :
    at_index xs i = Some old -> changed xs i (Some y) = replace_at xs i y.
  Proof.
    intros Hi. destruct (bounds xs i old Hi) as [Hlow Hhigh].
    by rewrite /changed /splice Hlow Hhigh.
  Qed.

  Lemma length_after xs i v old :
    at_index xs i = Some old ->
    S (length (changed xs i v)) = length xs + length (replacement v).
  Proof.
    intros Hi. have Hlen := splice_length xs i (i+1) (replacement v).
    rewrite (retired_one _ _ _ Hi) length_cons length_nil in Hlen. unfold changed. lia.
  Qed.
End Change.

Section Slot.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).
  Implicit Types (w after : state) (k : array_kind) (x old : Id)
    (h : sequence_header Id) (xs : list Id) (i : Z) (v : option Id).

  (* Only trusted built-in classes take the direct path. A published
     list subclass can still have a Python-defined item slot. *)
  Definition view w x :=
    match payloads (graph w) !! x with
    | Some (h,Published k xs) =>
        if bool_decide (sequence_class h = family_class ops k)
        then Some (k,h,xs) else None
    | _ => None
    end.

  Definition family w x := exact_family ops (graph w) x.

  Lemma view_kind w x :
    (λ t, t.1.1) <$> view w x = family w x.
  Proof.
    rewrite /view /family /exact_family.
    destruct (payloads (graph w) !! x) as [[h [k slots|k xs]]|]; try done.
    by destruct (bool_decide _).
  Qed.

  Lemma known w x k :
    family w x = Some k -> exists h xs, view w x = Some (k,h,xs).
  Proof.
    rewrite -(view_kind w x).
    destruct (view w x) as [[[j h] xs]|]; last discriminate. intros [= <-]. by exists h,xs.
  Qed.

  Lemma exposed w x k h xs :
    view w x = Some (k,h,xs) <->
    payloads (graph w) !! x = Some (h,Published k xs) /\
      sequence_class h = family_class ops k.
  Proof.
    rewrite /view. split.
    - destruct (payloads (graph w) !! x) as [[a [j slots|j ys]]|] eqn:Hrow; try discriminate.
      destruct (bool_decide _) eqn:Hclass; last discriminate.
      intros [= <- <- <-]. by apply bool_decide_eq_true in Hclass.
    - intros [Hrow Hclass]. by rewrite Hrow bool_decide_true.
  Qed.

  Lemma observed w x k h xs :
    view w x = Some (k,h,xs) ->
    family w x = Some k /\ contents table k w x = Some xs.
  Proof.
    intros Hview. split; first by rewrite -(view_kind w x) Hview.
    apply exposed in Hview as [Hrow _]. exact (public_contents ops _ _ _ _ _ Hrow).
  Qed.

  Variable reserve : index_reserve cfg.
  Local Notation error := (index_id reserve).

  (* A missed index never takes ownership of an assignment value.
     On a hit, exactly one edge is detached and passed to cleanup.
     Direct slot deletion shifts the tail without a resize request. *)
  Definition update w x h xs i v out after :=
    match at_index xs i with
    | Some old => out = Returned tt /\
        release_item table old (edit w x h (changed xs i v)) after
    | None => out = Raised error /\ after = w
    end.

  Lemma commit_hit w x h xs i v old :
    row w x h xs -> items_live (graph w) xs -> items_live (graph w) (replacement v) ->
    at_index xs i = Some old ->
    Indexed.committed table x w (changed xs i v) (edit w x h (changed xs i v)).
  Proof.
    intros Hrow Hxs Hv _. apply (GraphList.commit cfg w x h xs _ Hrow).
    by apply SequenceSplice.spliced_live.
  Qed.

  Lemma no_release w x h xs i v out after :
    at_index xs i = None ->
    update w x h xs i v out after <-> out = Raised error /\ after = w.
  Proof. intros Hi. by rewrite /update Hi. Qed.
End Slot.
