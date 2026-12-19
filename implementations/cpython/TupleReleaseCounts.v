From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects RootDrain TupleRelease.
From SnakeEyes.Iris Require Import CountedGraph QuietPrefix.
From SnakeEyes.CPython Require Import Increment ReferenceCounts ReleaseCounts ListCounts LeafCounts.

Section Retirement.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (t : Id) (xs : list Id)
    (d : object_record Id) (rs : gmultiset Id) (err : option Id).

  Lemma tuple_class_survives h t d xs :
    plain h t d xs -> heap_closed h -> live (delete t h) (class_id d).
  Proof.
    intros (Hd & Hkind & _) Hclosed.
    destruct (proj2 (Hclosed t _ Hd) _ (or_introl eq_refl)) as (c & bases & Hcls & Hbases).
    have Hne : t ≠ class_id d.
    { intros Heq. rewrite /object_at Heq in Hd. rewrite /object_at Hd in Hcls. congruence. }
    exists c. by rewrite /object_at lookup_delete_ne.
  Qed.

  Lemma reversed_pins rs xs : pinned rs (rev xs) = pinned rs xs.
  Proof.
    induction xs as [|x xs IH]; first done.
    rewrite /= /pinned list_to_set_disj_app !list_to_set_disj_cons list_to_set_disj_nil.
    rewrite /pinned in IH. multiset_solver.
  Qed.

  (* Transfer each occurrence to a temporary root. The order matters
     for drops, but no physical word changes on detaching the slots. *)
  Lemma static_tuple h t d xs rs err :
    plain h t d xs ->
    static_balance h (with_indicator rs err) t (class_id d)
      (with_indicator (pinned rs (rev xs)) err).
  Proof.
    intros (Hd & Hkind & Hattrs & Hedges).
    rewrite /static_balance (incoming_existing _ _ _ Hd) incoming_retirement
      -pins_indicator reversed_pins /pinned /record_edges Hkind Hattrs Hedges
      map_to_list_empty /=. multiset_solver.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.

  Theorem retire_tuple_counts h t d xs rs err :
    plain h t d xs -> heap_closed h ->
    low_count (ptr (class_id d)) (max_int u32) -∗
    other_counts ptr (λ _, outside) h (with_indicator rs err) t -∗
    low_count (ptr (class_id d)) (max_int u32) ∗
    physical_counts ptr (λ _, outside) (<[t := None]> h)
      (with_indicator (pinned rs (rev xs)) err) ∗ upper_words ptr (<[t := None]> h).
  Proof.
    intros Hplain Hclosed. apply retire_static_counts.
    - by eapply tuple_class_survives.
    - by apply static_tuple.
  Qed.
End Retirement.
