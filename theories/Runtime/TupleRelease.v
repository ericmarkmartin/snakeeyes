From Stdlib Require Import ssreflect List Bool.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects LastRoot RootDrain.
Import ListNotations.

(* A tuple with no subclass storage hands off its item references in
   reverse order. The logical object leaves the live graph, while its
   detached items are held independently until each drop. *)
Section Tuple.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (t x : Id) (d : object_record Id)
    (xs rest : list Id) (rs : gmultiset Id).

  Definition plain h t d xs :=
    object_at h t d ∧ kind d = TupleItems xs ∧ attributes d = ∅ ∧ extra_edges d = [].

  Lemma member h t d xs x :
    plain h t d xs -> x ∈ rev xs -> strong_edge d x.
  Proof.
    intros (_ & Hkind & _) Hx. right. right. right. rewrite Hkind.
    rewrite list_elem_of_In in Hx. by rewrite list_elem_of_In in_rev.
  Qed.

  Lemma ready h t d xs :
    plain h t d xs -> heap_closed h -> Forall (live h) (rev xs).
  Proof.
    intros Hplain Hclosed. apply Forall_forall. intros x Hx.
    by apply (proj1 (Hclosed _ _ (proj1 Hplain))), (member h t d xs).
  Qed.

  Lemma outside h rs t d xs :
    plain h t d xs -> last_root h rs t = true -> t ∉ pinned rs (rev xs).
  Proof.
    intros Hplain Hlast. rewrite /pinned gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
    apply last_root_exact in Hlast as [Hfree Hno].
    intros [Hin|Hin]; first done.
    apply (Hno t d (proj1 Hplain)). by apply (member h t d xs).
  Qed.

  (* The dropped slot itself is omitted. Later positions, including
     aliases, and edges from any other live object still count. *)
  Lemma item_last h rs t rest x :
    last_root (<[t := None]> h) (pinned rs rest) x = true ↔
      x ∉ rs ∧ x ∉ rest ∧ ∀ y d,y ≠ t -> object_at h y d -> ¬ strong_edge d x.
  Proof.
    rewrite last_root_exact /unheld /pinned gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
    split.
    - intros [Hfree Hno]. split; first tauto. split; first tauto.
      intros y d Hy Hd. apply (Hno y d). by rewrite /object_at lookup_insert_ne.
    - intros (Hfree & Htail & Hno). split; first tauto.
      intros y d Hd. rewrite /object_at in Hd. destruct (decide (y = t)) as [->|Hy].
      + by rewrite lookup_insert_eq in Hd.
      + rewrite lookup_insert_ne in Hd; last done. by apply (Hno y d).
  Qed.

  Lemma duplicate h rs t rest x :
    x ∈ rest -> last_root (<[t := None]> h) (pinned rs rest) x = false.
  Proof. intros Hx. apply not_true_is_false. rewrite item_last. tauto. Qed.
End Tuple.
