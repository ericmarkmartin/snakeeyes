From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Tracing EdgeTransfer.

(* The source record is already live. Only its extra edges change.
   The supplied target root justifies inserting an additional edge,
   including a duplicate occurrence or a self reference. *)
Section Install.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable src : Id.
  Variable d : object_record Id.
  Variable pre post : list Id.
  Local Notation prior := (detached h src d pre post).
  Local Notation short := (omit_edge d pre post).
  Hypothesis Hsrc : object_at h src d.

  Lemma installed_live x : live prior x -> live h x.
  Proof.
    intros [v Hv]. destruct (decide (src = x)) as [<-|Hne]; first by exists d.
    exists v. by rewrite /object_at /detached lookup_insert_ne in Hv.
  Qed.

  Lemma installed_class x : is_class prior x -> is_class h x.
  Proof.
    intros (v & bases & Hv & Hkind). destruct (decide (src = x)) as [<-|Hne].
    - rewrite /object_at /detached lookup_insert_eq in Hv.
      injection Hv as <-. by exists d,bases.
    - exists v,bases. by rewrite /object_at /detached lookup_insert_ne in Hv.
  Qed.

  Variable obj : Id.
  Hypothesis Hslot : extra_edges d = pre ++ obj :: post.

  Lemma installed_closed :
    heap_closed prior -> live prior obj -> heap_closed h.
  Proof.
    intros Hh Hobj x v Hv.
    destruct (decide (src = x)) as [<-|Hne].
    - have Hsame : v = d by unfold object_at in *; congruence.
      subst v.
      have Hprior : object_at prior src short by rewrite /object_at /detached lookup_insert_eq.
      destruct (Hh _ _ Hprior) as [Hedges Hclass]. split.
      + intros y Hy. apply installed_live. apply (split_edges _ _ _ _ Hslot) in Hy.
        destruct Hy as [Hy| ->]; [by apply Hedges|done].
      + intros y Hy. by apply installed_class,Hclass.
    - eapply record_valid_mono; [apply installed_live|apply installed_class|].
      apply (Hh x). by rewrite /object_at /detached lookup_insert_ne.
  Qed.

  Lemma installed_roots roots :
    rooted prior (roots ⊎ {[+ obj +]}) -> rooted h roots.
  Proof.
    intros Hr x Hx. apply installed_live,Hr. rewrite gmultiset_elem_of_disj_union. by left.
  Qed.
End Install.
