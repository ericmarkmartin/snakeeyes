From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects.

(* A simultaneous retirement of objects. A collector can run callbacks
   and process weak references before this step. It must reestablish the
   premises in the resulting world, including any resurrection. *)
Section Collection.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (group : gmap Id (object_record Id))
                 (origins : Id -> Prop) (x y : Id) (d : object_record Id).

  Inductive reachable_from (h : object_heap Id) (origins : Id -> Prop) : Id -> Prop :=
  | ReachRoot x : origins x -> reachable_from h origins x
  | ReachEdge x d y : reachable_from h origins x -> object_at h x d ->
      strong_edge d y -> reachable_from h origins y.

  Definition outside origins group := forall x, origins x -> group !! x = None.

  (* Edges inside the retiring group are unrestricted. Even an
     unreachable object left in the heap must have no dangling edges. *)
  Definition no_external_edges h group :=
    forall x d y, object_at h x d -> group !! x = None -> strong_edge d y ->
      group !! y = None.

  Definition tombstones group : gmap Id (option (object_record Id)) := (λ _, None) <$> group.
  Definition retire_group h group := tombstones group ∪ h.

  Lemma group_member_retired h group x d :
    group !! x = Some d -> retire_group h group !! x = Some None.
  Proof.
    intros Hmember. apply lookup_union_Some_raw. left.
    by rewrite /tombstones lookup_fmap Hmember.
  Qed.

  Lemma survivor_lookup h group x :
    group !! x = None -> retire_group h group !! x = h !! x.
  Proof.
    intros Hkeep. rewrite /retire_group lookup_union_r //.
    by rewrite /tombstones lookup_fmap Hkeep.
  Qed.

  Lemma surviving_object h group x d :
    object_at (retire_group h group) x d <-> group !! x = None /\ object_at h x d.
  Proof.
    destruct (group !! x) as [old|] eqn:Hx.
    - rewrite /object_at (group_member_retired _ _ _ _ Hx). split; [discriminate|].
      intros [Hbad _]. discriminate.
    - rewrite /object_at (survivor_lookup _ _ _ Hx). tauto.
  Qed.

  Lemma surviving_live h group x :
    group !! x = None -> live h x -> live (retire_group h group) x.
  Proof.
    intros Hkeep [d Hx]. exists d. apply surviving_object. done.
  Qed.

  Lemma retire_group_closed h group :
    heap_closed h -> no_external_edges h group -> heap_closed (retire_group h group).
  Proof.
    intros Hheap Hedges x d Hx. apply surviving_object in Hx as [Hkeep Hx].
    destruct (Hheap _ _ Hx) as [Hstrong Hclasses]. split; intros y Hy.
    - eapply surviving_live; [apply (Hedges x d y Hx Hkeep)|apply Hstrong]; assumption.
    - destruct (Hclasses _ Hy) as (c & bases & Hc & Hkind). exists c, bases.
      split; last done. apply surviving_object. split; last done.
      apply (Hedges x d y Hx Hkeep). by left.
  Qed.

  Lemma reachable_outside h group origins :
    outside origins group -> no_external_edges h group ->
    outside (reachable_from h origins) group.
  Proof.
    intros Horigins Hedges x Hreach. induction Hreach.
    - by apply Horigins.
    - eapply Hedges; eassumption.
  Qed.

  Lemma reachable_record_preserved h group origins x :
    outside origins group -> no_external_edges h group ->
    reachable_from h origins x -> retire_group h group !! x = h !! x.
  Proof.
    intros Hroots Hedges Hpath. apply survivor_lookup.
    exact (reachable_outside _ _ _ Hroots Hedges x Hpath).
  Qed.

  Lemma reachability_preserved h group origins :
    outside origins group -> no_external_edges h group ->
    forall x, reachable_from h origins x <-> reachable_from (retire_group h group) origins x.
  Proof.
    intros Horigins Hedges x.
    have Hsafe := reachable_outside _ _ _ Horigins Hedges.
    split; intros Hpath; induction Hpath as [x Hx|x d y Hpath IH Hx Hy].
    - by apply ReachRoot.
    - eapply ReachEdge; [exact IH| |exact Hy]. apply surviving_object.
      split; [by apply Hsafe|done].
    - by apply ReachRoot.
    - apply surviving_object in Hx as [_ Hx]. eapply ReachEdge; eassumption.
  Qed.

  (* The update permits smaller isolated groups as well as the whole
     complement of the reachable objects. No tracing algorithm is assumed. *)
  Definition all_unreachable h origins group :=
    forall x d, group !! x = Some d <-> object_at h x d /\ ~ reachable_from h origins x.

  Lemma all_unreachable_safe h origins group :
    all_unreachable h origins group -> outside origins group /\ no_external_edges h group.
  Proof.
    intros Hall. split.
    - intros x Hroot. destruct (group !! x) as [d|] eqn:Hx; last done.
      apply Hall in Hx as [_ Hbad]. exfalso. apply Hbad. by apply ReachRoot.
    - intros x d y Hx Hkeep Hedge. destruct (group !! y) as [v|] eqn:Hy; last done.
      apply Hall in Hy as [_ Hbad].
      assert (Hmissing : group !! x = Some d).
      { apply Hall. split; first done. intros Hp. apply Hbad. eapply ReachEdge; eassumption. }
      congruence.
  Qed.
End Collection.
