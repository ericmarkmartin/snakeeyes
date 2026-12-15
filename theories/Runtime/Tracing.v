From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects Collection.

Section Mark.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (d : object_record Id)
    (roots : gmultiset Id) (seen scanned : gset Id) (x y : Id).

  Definition children d : gset Id :=
    {[class_id d]} ∪ list_to_set (map_to_list (attributes d)).*2 ∪
      list_to_set (extra_edges d) ∪
      match kind d with
      | ClassBases bases => list_to_set bases
      | TupleItems items => list_to_set items
      | Ordinary => ∅
      end.

  Definition successors h x : gset Id :=
    match h !! x with Some (Some d) => children d | _ => ∅ end.

  Lemma children_exact d y :
    y ∈ children d <-> strong_edge d y.
  Proof.
    have Hattrs : y ∈ (map_to_list (attributes d)).*2 <->
      (exists key, attributes d !! key = Some y).
    { rewrite list_elem_of_fmap. split.
      - intros ([key value] & -> & Hkv). exists key. by apply elem_of_map_to_list.
      - intros (key & Hkey). exists (key,y). split; first done. by apply elem_of_map_to_list. }
    rewrite /children !elem_of_union elem_of_singleton !elem_of_list_to_set Hattrs
      /strong_edge /class_edge.
    destruct (kind d); rewrite ?elem_of_empty ?elem_of_list_to_set; naive_solver.
  Qed.

  Lemma successors_exact h x y :
    y ∈ successors h x <-> exists d, object_at h x d /\ strong_edge d y.
  Proof.
    rewrite /successors /object_at. destruct (h !! x) as [[d|]|];
      rewrite ?children_exact ?elem_of_empty; naive_solver.
  Qed.

  Definition rooted h roots := forall x, x ∈ roots -> live h x.
  Definition reaches h roots := reachable_from h (λ x, x ∈ roots).

  Lemma reachable_live h roots x :
    heap_closed h -> rooted h roots -> reaches h roots x -> live h x.
  Proof.
    intros Hclosed Hroots [v Hroot|source d v _ Hsource Hedge].
    - by apply Hroots.
    - exact (proj1 (Hclosed _ _ Hsource) _ Hedge).
  Qed.

  (* Each step scans one newly discovered object. Duplicate roots,
     repeated fields, and cycles do not consume additional scans. *)
  Fixpoint mark_loop (fuel : nat) h scanned seen : gset Id :=
    match fuel with
    | O => seen
    | S remaining =>
        match elements (seen ∖ scanned) with
        | [] => seen
        | x :: _ => mark_loop remaining h ({[x]} ∪ scanned) (successors h x ∪ seen)
        end
    end.

  Definition mark h roots := mark_loop (size (dom h : gset Id)) h ∅ (dom roots).

  Definition frontier h roots scanned seen :=
    scanned ⊆ seen /\ dom roots ⊆ seen /\
    (forall x, x ∈ seen -> reaches h roots x) /\
    (forall x, x ∈ scanned -> successors h x ⊆ seen).

  Lemma scan_preserves h roots scanned seen x :
    frontier h roots scanned seen -> x ∈ seen ->
    frontier h roots ({[x]} ∪ scanned) (successors h x ∪ seen).
  Proof.
    intros (Hsub & Hroots & Hsound & Hclosed) Hx.
    split; first set_solver. split; first set_solver. split.
    - intros y. rewrite elem_of_union. intros [Hy|Hy]; last by apply Hsound.
      apply successors_exact in Hy as (d & Hd & Hedge).
      eapply ReachEdge; [by apply Hsound|exact Hd|exact Hedge].
    - intros y. rewrite elem_of_union elem_of_singleton. intros [->|Hy]; first set_solver.
      specialize (Hclosed _ Hy). set_solver.
  Qed.

  Lemma frontier_complete h roots scanned seen :
    frontier h roots scanned seen -> seen ⊆ scanned ->
    forall x, x ∈ seen <-> reaches h roots x.
  Proof.
    intros (_ & Hroots & Hsound & Hclosed) Hdone x. split; first by apply Hsound.
    intros Hreach. induction Hreach as [x Hroot|x d y _ IH Hx Hy].
    - by apply Hroots, gmultiset_elem_of_dom.
    - apply (Hclosed _ (Hdone _ IH)), successors_exact. by exists d.
  Qed.

  Lemma seen_in_heap h roots scanned seen :
    heap_closed h -> rooted h roots -> frontier h roots scanned seen ->
    seen ⊆ dom h.
  Proof.
    intros Hheap Hroot (_ & _ & Hsound & _) x Hx. rewrite elem_of_dom.
    destruct (reachable_live _ _ _ Hheap Hroot (Hsound _ Hx)) as (d & Hd).
    by exists (Some d).
  Qed.

  Lemma mark_loop_exact fuel h roots scanned seen :
    heap_closed h -> rooted h roots -> frontier h roots scanned seen ->
    (size (dom h : gset Id) <= size scanned + fuel)%nat ->
    forall x, x ∈ mark_loop fuel h scanned seen <-> reaches h roots x.
  Proof.
    intros Hheap Hroots. revert scanned seen.
    induction fuel as [|fuel IH]; intros scanned seen Hfrontier Hfuel; simpl.
    - apply (frontier_complete _ _ scanned); first done.
      have Hsize : (size seen <= size (dom h : gset Id))%nat.
      { apply subseteq_size. exact (seen_in_heap _ _ _ _ Hheap Hroots Hfrontier). }
      have -> : scanned = seen.
      { apply set_subseteq_size_eq; first exact (proj1 Hfrontier). lia. }
      done.
    - destruct (elements (seen ∖ scanned)) as [|x rest] eqn:Hnext.
      + apply (frontier_complete _ _ scanned); first done.
        apply elements_empty_inv in Hnext. set_solver.
      + have [Hx Hfresh] : x ∈ seen /\ x ∉ scanned.
        { apply elem_of_difference, elem_of_elements. rewrite Hnext. by left. }
        apply IH; first by apply scan_preserves.
        have Hdisj : ({[x]} : gset Id) ## scanned by set_solver.
        rewrite (size_union _ _ Hdisj) size_singleton. lia.
  Qed.

  Theorem mark_exact h roots :
    heap_closed h -> rooted h roots -> forall x, x ∈ mark h roots <-> reaches h roots x.
  Proof.
    intros Hheap Hroot. apply mark_loop_exact; [done|done| |lia].
    split; first set_solver. split; first done. split.
    - intros x Hx. apply ReachRoot. by apply gmultiset_elem_of_dom.
    - set_solver.
  Qed.
End Mark.


Section Sweep.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (d : object_record Id)
    (roots more : gmultiset Id) (x y : Id).

  Definition records h : gmap Id (object_record Id) := omap id h.

  Definition candidates h roots : gmap Id (object_record Id) :=
    let marked := mark h roots in
    filter (λ entry, entry.1 ∉ marked) (records h).

  Definition sweep h roots := retire_group h (candidates h roots).

  Lemma candidate_lookup h roots x d :
    candidates h roots !! x = Some d <-> object_at h x d /\ x ∉ mark h roots.
  Proof. by rewrite /candidates map_lookup_filter_Some /records lookup_omap_id_Some. Qed.

  Lemma candidates_exact h roots :
    heap_closed h -> rooted h roots ->
    all_unreachable h (λ x, x ∈ roots) (candidates h roots).
  Proof.
    intros Hclosed Hroots x d. rewrite candidate_lookup.
    by rewrite (mark_exact _ _ Hclosed Hroots).
  Qed.

  Lemma sweep_record h roots x d :
    object_at (sweep h roots) x d <-> object_at h x d /\ x ∈ mark h roots.
  Proof.
    rewrite /sweep surviving_object. split.
    - intros [Hnone Hx]. split; first done. destruct (decide (x ∈ mark h roots)); first done.
      have Hmember : candidates h roots !! x = Some d by apply candidate_lookup.
      congruence.
    - intros [Hx Hmark]. split; last done.
      destruct (candidates h roots !! x) as [other|] eqn:Hmember; last done.
      by apply candidate_lookup in Hmember as [_ Hbad].
  Qed.

  Lemma sweep_partition h roots :
    candidates h roots ##ₘ records (sweep h roots) /\
    records h = candidates h roots ∪ records (sweep h roots).
  Proof.
    split.
    - apply map_disjoint_spec. intros x d e Hd He.
      apply candidate_lookup in Hd as [_ Hnot].
      apply lookup_omap_id_Some in He. by apply sweep_record in He as [_ Hmarked].
    - apply map_eq. intros x. destruct (candidates h roots !! x) as [d|] eqn:Hx.
      + rewrite (lookup_union_Some_l _ _ _ _ Hx) /records lookup_omap_id_Some.
        by apply candidate_lookup in Hx as [Hd _].
      + by rewrite lookup_union_r // /records !lookup_omap /sweep (survivor_lookup _ _ _ Hx).
  Qed.

  Lemma sweep_live h roots x :
    heap_closed h -> rooted h roots ->
    live (sweep h roots) x <-> reaches h roots x.
  Proof.
    intros Hclosed Hroot. split.
    - intros (d & Hd). apply sweep_record in Hd as [_ Hmark].
      by apply (mark_exact _ _ Hclosed Hroot).
    - intros Hreach. destruct (reachable_live _ _ _ Hclosed Hroot Hreach) as (d & Hd).
      exists d. apply sweep_record. split; first done. by apply (mark_exact _ _ Hclosed Hroot).
  Qed.

  Lemma sweep_valid h roots :
    heap_closed h -> rooted h roots ->
    heap_closed (sweep h roots) /\ rooted (sweep h roots) roots /\
    forall x, reaches h roots x <-> reaches (sweep h roots) roots x.
  Proof.
    intros Hclosed Hroots.
    destruct (all_unreachable_safe _ _ _ (candidates_exact _ _ Hclosed Hroots)) as [Hout Hedges].
    split; first by apply retire_group_closed. split.
    - intros x Hx. apply (sweep_live _ _ _ Hclosed Hroots). by apply ReachRoot.
    - by apply reachability_preserved.
  Qed.

  Lemma nothing_left h roots :
    heap_closed h -> rooted h roots -> candidates (sweep h roots) roots = ∅.
  Proof.
    intros Hclosed Hroot. destruct (sweep_valid _ _ Hclosed Hroot) as (Hs & Hr & Hreach).
    apply map_empty. intros x.
    destruct (candidates (sweep h roots) roots !! x) as [d|] eqn:Hx; last done.
    apply (candidates_exact _ _ Hs Hr) in Hx as [Hd Hdead]. exfalso.
    apply Hdead, Hreach, (sweep_live _ _ _ Hclosed Hroot). by exists d.
  Qed.

  Theorem sweep_idempotent h roots :
    heap_closed h -> rooted h roots -> sweep (sweep h roots) roots = sweep h roots.
  Proof.
    intros Hclosed Hroot. unfold sweep at 1.
    by rewrite (nothing_left _ _ Hclosed Hroot) /retire_group /tombstones fmap_empty left_id_L.
  Qed.

  Lemma reaches_more_roots h roots more x :
    (forall y, y ∈ roots -> y ∈ more) -> reaches h roots x -> reaches h more x.
  Proof.
    intros Hmore Hpath. induction Hpath as [x Hx|x d y _ IH Hx Hy].
    - by apply ReachRoot, Hmore.
    - eapply ReachEdge; eassumption.
  Qed.

  (* A new root can save all of its descendants including an entire
     cycle. Recompute after callbacks instead of reusing a stale mark. *)
  Lemma rescue_path h roots x y :
    heap_closed h -> rooted h roots -> live h x ->
    reaches h {[+ x +]} y ->
    live (sweep h (roots ⊎ {[+ x +]})) y.
  Proof.
    intros Hclosed Hroot Hx Hpath.
    have Hvalid : rooted h (roots ⊎ {[+ x +]}).
    { intros z. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
      intros [Hz| ->]; [by apply Hroot|done]. }
    apply (sweep_live _ _ _ Hclosed Hvalid).
    eapply reaches_more_roots; last exact Hpath.
    intros z Hz. rewrite gmultiset_elem_of_disj_union. by right.
  Qed.
End Sweep.
