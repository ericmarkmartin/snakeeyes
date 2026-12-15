From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Mutation
  SequenceStorage SequenceProducts GraphCollection GraphCollectionAPI SnapshotRetirement.
Import ListNotations.

(* At the boundary of a call, every list and tuple row is published.
   Builders can still have private slots during construction. *)
Section Rows.
  Context `{Countable Id}.
  Implicit Types (w : queue_state Id) (g : sequence_world Id) (x y : Id)
    (h : sequence_header Id) (xs ys : list Id) (k : array_kind).

  Definition public g :=
    forall x h phase, payloads g !! x = Some (h,phase) ->
      exists k xs, phase = Published k xs.

  Definition row w x h xs := payloads (graph w) !! x = Some (h,Published ListPayload xs).

  Lemma public_empty g : payloads g = ∅ -> public g.
  Proof. intros Hmap x h phase. by rewrite Hmap lookup_empty. Qed.

  Lemma public_put g x h k xs :
    public g -> public (put_payload g x h (Published k xs)).
  Proof.
    intros Hp y hdr phase. rewrite /put_payload /=.
    destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq. intros [= _ <-]. by exists k,xs.
    - rewrite lookup_insert_ne //. apply Hp.
  Qed.

  Lemma public_remove g x : public g -> public (retire g x).
  Proof.
    intros Hp y hdr phase. rewrite /retire /=.
    destruct (decide (x = y)) as [->|Hne]; first by rewrite lookup_delete_eq.
    rewrite lookup_delete_ne //. apply Hp.
  Qed.

  Lemma fresh_row w x :
    consistent (graph w) -> heap w !! x = None -> payloads (graph w) !! x = None.
  Proof.
    intros Hok Hfresh. destruct (payloads (graph w) !! x) as [[h phase]|] eqn:Hrow; last done.
    have Hobj := Hok _ _ _ Hrow. by rewrite /object_at Hfresh in Hobj.
  Qed.

  Definition edit w x h ys :=
    QueueState (put_payload (graph w) x h (Published ListPayload ys))
      (waiting w) (retained w) (spare w).

  Lemma changed w x h ys : row (edit w x h ys) x h ys.
  Proof. by rewrite /row /edit /put_payload /= lookup_insert_eq. Qed.

  Lemma distinct_row w x y h xs hdr ys :
    x ≠ y -> row w y hdr xs -> row (edit w x h ys) y hdr xs.
  Proof. intros Hne. by rewrite /row /edit /put_payload /= lookup_insert_ne. Qed.

  Variable cfg : collection_config Id.
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).

  Lemma known w k x xs :
    public (graph w) -> contents table k w x = Some xs -> stored (graph w) k x xs.
  Proof.
    intros Hp. change (storage_contents k (graph w) x = Some xs -> stored (graph w) k x xs).
    rewrite /storage_contents. destruct (payloads (graph w) !! x) as [[h phase]|] eqn:Hrow;
      last discriminate.
    destruct (Hp x h phase Hrow) as (j & items & ->).
    destruct k,j; try discriminate; simpl; rewrite initialized_full;
      intros [= <-]; by exists h.
  Qed.

  Lemma edited_contents w x h ys :
    contents table ListPayload (edit w x h ys) x = Some ys.
  Proof. exact (public_contents ops _ _ _ _ _ (changed w x h ys)). Qed.

  Lemma edited_other w k x h ys y :
    x ≠ y -> contents table k (edit w x h ys) y = contents table k w y.
  Proof. intros Hne. by rewrite /storage /storage_contents /edit /put_payload /= lookup_insert_ne. Qed.

  Lemma commit w x h xs ys :
    row w x h xs -> items_live (graph w) ys ->
    Indexed.committed table x w ys (edit w x h ys).
  Proof.
    intros Hrow Hlive. split; last apply edited_contents.
    split; first done. by exists h,xs.
  Qed.

  (* Replacing a list's edges changes neither the existing classes nor
     the source identity. All candidate addresses stay available. *)
  Lemma safe_edit w x h xs ys :
    safe cfg w -> consistent (graph w) -> row w x h xs -> safe cfg (edit w x h ys).
  Proof.
    intros Hsafe Hok Hrow. have Hx := Hok _ _ _ Hrow.
    destruct Hsafe as [Hsrc Hopaque Hclasses Hmemory Hfault Hdistinct Hfresh].
    constructor.
    - by apply live_insert.
    - have Hne : x ≠ source_id cfg by intros ->; rewrite /row Hopaque in Hrow.
      by rewrite /edit /put_payload /= lookup_insert_ne.
    - intros k. destruct (Hclasses k) as (d & bases & Hd & Hkind).
      have Hne : x ≠ family_class ops k.
      { intros ->. unfold object_at in Hx,Hd. unfold heap in Hd.
        have Heq : d = sequence_record h (Published ListPayload xs) by congruence.
        subst d. exact (never_class _ _ _ Hkind). }
      exists d,bases. split; last done. by rewrite /object_at /heap /edit /put_payload /= lookup_insert_ne.
    - by apply live_insert.
    - intros e. apply live_insert. exact (Hfault e).
    - exact Hdistinct.
    - intros y Hy. have Hfresh' := Hfresh y Hy.
      have Hne := distinct_from_live w y x Hfresh' (ex_intro _ _ Hx).
      rewrite /heap /edit /put_payload /= lookup_insert_ne; done.
  Qed.
End Rows.
