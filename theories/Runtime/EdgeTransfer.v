From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Collection Tracing LastRoot.

(* A frame or another owner can transfer one stored strong occurrence
   to a temporary before releasing it. The list split distinguishes
   occurrences even when several slots refer to the same target. *)
Definition omit_edge {Id} (d : object_record Id) (pre post : list Id) :=
  ObjectRecord (class_id d) (kind d) (attributes d) (pre ++ post).

Section Transfer.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable src : Id.
  Variable d : object_record Id.
  Variable pre post : list Id.
  Variable obj : Id.

  Definition detached : object_heap Id := <[src := Some (omit_edge d pre post)]> h.

  Hypothesis Hsrc : object_at h src d.
  Hypothesis Hslot : extra_edges d = pre ++ obj :: post.

  Lemma split_edges y :
    strong_edge d y ↔ strong_edge (omit_edge d pre post) y ∨ y = obj.
  Proof.
    rewrite /strong_edge /class_edge /= Hslot !elem_of_app elem_of_cons.
    naive_solver.
  Qed.

  Lemma moved_edge :
    strong_edge d obj.
  Proof. apply split_edges. by right. Qed.

  Lemma target_live : heap_closed h -> live h obj.
  Proof. intros Hh. exact (proj1 (Hh _ _ Hsrc) obj moved_edge). Qed.

  Lemma edges_after x y :
    y ∈ successors h x ↔ y ∈ successors detached x ∨ (x = src ∧ y = obj).
  Proof.
    destruct (decide (src = x)) as [<-|Hneq].
    - unfold object_at in Hsrc. rewrite /successors /detached lookup_insert_eq Hsrc.
      rewrite !children_exact split_edges. tauto.
    - rewrite /successors /detached lookup_insert_ne //.
      split; [by left|naive_solver].
  Qed.

  Lemma detached_closed : heap_closed h -> heap_closed detached.
  Proof.
    intros Hh.
    have Hclass : ∀ y, is_class h y -> is_class detached y.
    { intros y (v & bases & Hv & Hbases). destruct (decide (src = y)) as [<-|Hne].
      - have Heq : v = d by unfold object_at in *; congruence.
        subst v.
        exists (omit_edge d pre post),bases. split; last done.
        by rewrite /object_at /detached lookup_insert_eq.
      - exists v,bases. by rewrite /object_at /detached lookup_insert_ne. }
    intros y v Hy. eapply record_valid_mono; [unfold detached; apply live_insert|exact Hclass|].
    rewrite /object_at /detached in Hy. destruct (decide (src = y)) as [<-|Hne].
    - rewrite lookup_insert_eq in Hy. injection Hy as <-.
      split; last exact (proj2 (Hh _ _ Hsrc)).
      intros z Hz. apply (proj1 (Hh _ _ Hsrc)). apply split_edges. by left.
    - rewrite lookup_insert_ne // in Hy. exact (Hh _ _ Hy).
  Qed.

  Lemma detached_rooted roots :
    heap_closed h -> rooted h roots -> rooted detached (roots ⊎ {[+ obj +]}).
  Proof.
    intros Hh Hr x. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
    intros [Hx| ->]; apply live_insert; [by apply Hr|by apply target_live].
  Qed.

  (* Forward reachability is preserved even when the source is garbage.
     The reverse direction needs a path to the source, since adding a
     temporary root to garbage could keep a previously unreachable
     object alive. *)
  Lemma transfer_reaches roots y :
    reaches h roots y -> reaches detached (roots ⊎ {[+ obj +]}) y.
  Proof.
    intros Hpath. induction Hpath as [x Hroot|x v z _ IH Hv Hedge].
    - apply ReachRoot. rewrite gmultiset_elem_of_disj_union. by left.
    - have Hy : z ∈ successors h x by apply successors_exact; exists v.
      apply edges_after in Hy as [Hy|[_ ->]].
      + apply successors_exact in Hy as (record & Hrec & Hz).
        eapply ReachEdge; [exact IH|exact Hrec|exact Hz].
      + apply ReachRoot. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
        by right.
  Qed.

  Lemma transfer_exact roots y :
    reaches h roots src ->
    (reaches detached (roots ⊎ {[+ obj +]}) y ↔ reaches h roots y).
  Proof.
    intros Howner. split; last apply transfer_reaches.
    intros Hpath. induction Hpath as [x Hroot|x v z _ IH Hv Hedge].
    - rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton in Hroot.
      destruct Hroot as [Hx| ->]; first by apply ReachRoot.
      eapply ReachEdge; [exact Howner|exact Hsrc|exact moved_edge].
    - have Hz : z ∈ successors h x.
      { apply edges_after. left. apply successors_exact. by exists v. }
      apply successors_exact in Hz as (record & Hrec & Hz).
      eapply ReachEdge; [exact IH|exact Hrec|exact Hz].
  Qed.

  Lemma transfer_mark roots :
    heap_closed h -> rooted h roots -> reaches h roots src ->
    mark detached (roots ⊎ {[+ obj +]}) = mark h roots.
  Proof.
    intros Hh Hr Howner. apply set_eq. intros y.
    rewrite (mark_exact _ _ (detached_closed Hh) (detached_rooted _ Hh Hr)).
    rewrite (mark_exact _ _ Hh Hr). by apply transfer_exact.
  Qed.

  Lemma last_root_edges (graph : object_heap Id) roots y :
    last_root graph roots y = true ↔
      y ∉ roots ∧ ∀ x, y ∉ successors graph x.
  Proof.
    rewrite last_root_exact /unheld. split; intros [Hfree Hno]; split; first done; try done.
    - intros x. rewrite successors_exact. naive_solver.
    - intros x record Hx Hy. apply (Hno x). apply successors_exact. by exists record.
  Qed.

  (* The temporary protects the detached target until its release.
     This equivalence also covers cycles and unreachable owners. *)
  Lemma transfer_last_root roots y :
    last_root detached (roots ⊎ {[+ obj +]}) y = last_root h roots y.
  Proof.
    apply Bool.eq_true_iff_eq. rewrite !last_root_edges.
    rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
    split; intros [Hfree Hno].
    - split; first tauto. intros x. rewrite edges_after. specialize (Hno x). tauto.
    - split.
      + specialize (Hno src). rewrite edges_after in Hno. tauto.
      + intros x. specialize (Hno x). rewrite edges_after in Hno. tauto.
  Qed.

  Lemma duplicate_remains roots :
    obj ∈ pre ++ post -> last_root detached roots obj = false.
  Proof.
    intros Hlive. eapply edge_keeps_live with (y:=src) (d:=omit_edge d pre post).
    - by rewrite /object_at /detached lookup_insert_eq.
    - right. right. by left.
  Qed.
End Transfer.
