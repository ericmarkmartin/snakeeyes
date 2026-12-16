From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Tracing Collection.

Section Isolated.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x : Id) (rs : gmultiset Id).

  (* Ignore self references. An object can retain itself internally
     without providing a path from any other root. *)
  Definition check_no_incoming h x :=
    forallb (λ entry, bool_decide (entry.1 = x ∨ x ∉ children entry.2))
      (map_to_list (records h)).

  Lemma check_no_incoming_ok h x :
    check_no_incoming h x = true <-> no_incoming h x.
  Proof.
    rewrite /check_no_incoming forallb_forall. split.
    - intros Hall y d Hne Hat.
      have Hin : In (y,d) (map_to_list (records h)).
      { apply list_elem_of_In, elem_of_map_to_list. by rewrite /records lookup_omap Hat. }
      specialize (Hall _ Hin). apply bool_decide_eq_true in Hall.
      rewrite -children_exact. by destruct Hall.
    - intros Hall [y d] Hin. apply bool_decide_eq_true. cbn [fst snd].
      destruct (decide (y = x)) as [->|Hne]; first by left.
      right. rewrite children_exact. apply (Hall y d Hne).
      apply list_elem_of_In, elem_of_map_to_list in Hin.
      rewrite /records lookup_omap in Hin. unfold object_at.
      destruct (h !! y) as [[r|]|] eqn:Hy; rewrite Hy in Hin; simpl in *; congruence.
  Qed.

  Lemma requires_root h x rs :
    no_incoming h x -> reaches h rs x -> x ∈ rs.
  Proof.
    intros Hn Hr. induction Hr as [y Hy|y d v _ IH Hy Hedge]; first done.
    destruct (decide (y = v)) as [->|Hne]; first by apply IH.
    exfalso. exact (Hn y d Hne Hy Hedge).
  Qed.

  Theorem root_only h x rs :
    heap_closed h -> rooted h rs -> no_incoming h x ->
    (live (sweep h rs) x <-> x ∈ rs).
  Proof.
    intros Hclosed Hr Hn. rewrite sweep_live //.
    split; [by apply requires_root|intros; by constructor].
  Qed.
End Isolated.
