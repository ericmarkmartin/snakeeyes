From Stdlib Require Import Bool List ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.

(* The argument multiset excludes exactly the occurrence being
   released. Check all incoming edges, including self-edges. A cycle
   will therefore be left for separate tracing/collection work. *)
Section Last.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (x y : Id).

  Definition unheld h rs x :=
    x ∉ rs /\ forall y d, object_at h y d -> ~ strong_edge d x.

  Definition last_root h rs x :=
    bool_decide (x ∉ rs) &&
      forallb (λ entry, bool_decide (x ∉ children entry.2)) (map_to_list (records h)).

  Lemma last_root_exact h rs x : last_root h rs x = true <-> unheld h rs x.
  Proof.
    rewrite /last_root andb_true_iff bool_decide_eq_true forallb_forall.
    split; intros [Hfree Hno]; split; first done; try exact Hfree.
    - intros y d Hd Hedge.
      have Hin : In (y,d) (map_to_list (records h)).
      { by rewrite -list_elem_of_In elem_of_map_to_list /records lookup_omap_id_Some. }
      specialize (Hno _ Hin). rewrite bool_decide_eq_true /= children_exact in Hno. done.
    - intros [y d] Hin. rewrite bool_decide_eq_true /= children_exact.
      rewrite -list_elem_of_In elem_of_map_to_list /records lookup_omap_id_Some in Hin.
      by apply (Hno y d).
  Qed.

  Lemma last_unreachable h rs x :
    last_root h rs x = true -> ~ reaches h rs x.
  Proof.
    rewrite last_root_exact. intros [Hfree Hiso] Hreach.
    inversion Hreach as [y Hroot|y d z Hp Hd Hedge]; subst.
    - exact (Hfree Hroot).
    - exact (Hiso _ _ Hd Hedge).
  Qed.

  Lemma last_isolated h rs x :
    last_root h rs x = true -> no_incoming h x.
  Proof. rewrite last_root_exact. intros [_ Hno] y d _. apply Hno. Qed.

  Lemma extra_root h rs x :
    last_root h (rs ⊎ {[+ x +]}) x = false.
  Proof.
    apply not_true_is_false. rewrite last_root_exact. intros [Hfree _].
    apply Hfree. multiset_solver.
  Qed.

  Lemma edge_keeps_live h rs x y d :
    object_at h y d -> strong_edge d x -> last_root h rs x = false.
  Proof.
    intros Hd Hedge. apply not_true_is_false. rewrite last_root_exact.
    intros [_ Hno]. by apply (Hno _ _ Hd).
  Qed.
End Last.
