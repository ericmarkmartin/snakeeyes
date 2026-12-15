From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage SequenceProducts
  GraphCollection GraphCollectionAPI QueueSchedule.

Section Retirement.
  Context `{Countable Id}.
  Implicit Types (g : sequence_world Id) (w : queue_state Id) (x y : Id).

  (* The table row is removed, while the graph records a tombstone.
     No later allocation can mistake the retired ID for a candidate. *)
  Definition retire g x :=
    SequenceWorld (<[x := None]> (sequence_heap g)) (delete x (payloads g)).

  Lemma consistent_after g x : consistent g -> consistent (retire g x).
  Proof.
    intros Hconsistent y h phase.
    rewrite /retire /object_at /=.
    destruct (decide (x = y)) as [->|Hne].
    - by rewrite lookup_delete_eq.
    - rewrite lookup_delete_ne // lookup_insert_ne //. apply Hconsistent.
  Qed.

  Lemma live_after g x y :
    x ≠ y -> live (sequence_heap g) y -> live (sequence_heap (retire g x)) y.
  Proof. intros Hne [d Hd]. exists d. by rewrite /object_at /= lookup_insert_ne. Qed.

  Lemma class_after g x y :
    x ≠ y -> is_class (sequence_heap g) y -> is_class (sequence_heap (retire g x)) y.
  Proof.
    intros Hne (d & bases & Hd & Hkind). exists d,bases. split; last done.
    by rewrite /object_at /= lookup_insert_ne.
  Qed.

  Lemma absent_after g x k :
    sequence_heap (retire g x) !! x = Some None /\
    storage_contents k (retire g x) x = None.
  Proof. by rewrite /storage_contents /retire /= lookup_insert_eq lookup_delete_eq. Qed.

  Lemma other_after g x y k :
    x ≠ y -> storage_contents k (retire g x) y = storage_contents k g y.
  Proof. intros Hne. by rewrite /storage_contents /retire /= lookup_delete_ne. Qed.

  Definition reclaim w x :=
    QueueState (retire (graph w) x) (waiting w) (retained w) (spare w).

  Variable cfg : collection_config Id.
  Local Notation src := (source_id cfg).
  Local Notation ops := (operations cfg).

  Definition private x := x ≠ src /\ x ≠ memory cfg /\
    (forall e, x ≠ report cfg e) /\ (forall k, x ≠ family_class ops k).

  Lemma reserved_private w x :
    safe cfg w -> heap w !! x = None -> private x.
  Proof.
    intros Hsafe Hfresh.
    have Hne := distinct_from_live w x.
    split; first exact (Hne _ Hfresh (source_live cfg w Hsafe)).
    split; first exact (Hne _ Hfresh (memory_live cfg w Hsafe)).
    split.
    - intros e. exact (Hne _ Hfresh (fault_live cfg w Hsafe e)).
    - intros k. exact (Hne _ Hfresh (live_class _ _ (classes cfg w Hsafe k))).
  Qed.

  Lemma safe_reclaim w x :
    safe cfg w -> private x -> live (heap w) x -> safe cfg (reclaim w x).
  Proof.
    intros [Hsource Hopaque Hclasses Hmemory Hreport Hdistinct Havailable]
      [Hsrc [Hmem [Herr Hcls]]] Hx. constructor.
    - exact (live_after _ _ _ Hsrc Hsource).
    - by rewrite /reclaim /retire /= lookup_delete_ne.
    - intros k. exact (class_after _ _ _ (Hcls k) (Hclasses k)).
    - exact (live_after _ _ _ Hmem Hmemory).
    - intros e. exact (live_after _ _ _ (Herr e) (Hreport e)).
    - exact Hdistinct.
    - intros y Hy. have Hfresh := Havailable y Hy.
      have Hne := distinct_from_live w y x Hfresh Hx.
      rewrite /heap /reclaim /retire /= lookup_insert_ne; [done|done].
  Qed.

  Lemma no_reuse w x :
    safe cfg (reclaim w x) -> x ∉ spare (reclaim w x).
  Proof.
    intros Hsafe Hin.
    have Hfresh := available _ _ Hsafe x Hin.
    by rewrite /heap /reclaim /retire /= lookup_insert_eq in Hfresh.
  Qed.

  Lemma second_preserved w x y k :
    x ≠ y ->
    contents (storage cfg) k (reclaim w x) y = contents (storage cfg) k w y.
  Proof. exact (other_after (graph w) x y k). Qed.

  (* An empty second result refers only to its class, so it cannot
     introduce a new incoming edge to the older temporary. *)
  Lemma after_empty w x y k later :
    x ≠ y -> private x -> waiting w = [] -> no_incoming (heap w) x ->
    no_incoming (heap (committed cfg w k y later)) x.
  Proof.
    intros Hne [_ [_ [_ Hcls]]] Hempty Hnone z d Hz Hrow Hedge.
    rewrite /object_at /heap /committed /copied /= Hempty in Hrow.
    destruct (decide (y = z)) as [->|Hother].
    - rewrite lookup_insert_eq in Hrow. injection Hrow as <-.
      apply sequence_edge in Hedge as [Hedge|Hedge].
      + destruct Hedge as [[Hedge|Hbad]|[(name & Hname)|[Hbad|Hbad]]].
        * by apply (Hcls k).
        * exact Hbad.
        * by rewrite /= lookup_empty in Hname.
        * by rewrite /= elem_of_nil in Hbad.
        * exact Hbad.
      + by rewrite /= elem_of_nil in Hedge.
    - rewrite lookup_insert_ne // in Hrow. exact (Hnone z d Hz Hrow Hedge).
  Qed.

  Lemma cancelled_empty w f n k :
    waiting w = [] -> cancelled w f n k = w.
  Proof.
    destruct w as [g xs saved later]. cbn. intros ->.
    have Hparts := QueueSchedule.partition f n k ([] : list Id).
    symmetry in Hparts. apply app_eq_nil in Hparts as [Hheld Hrest].
    apply app_eq_nil in Hrest as [_ Hunread].
    by rewrite /cancelled /= Hheld Hunread.
  Qed.
End Retirement.
