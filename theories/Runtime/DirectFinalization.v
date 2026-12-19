From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects LastRoot Finalizers.
Require SnakeEyes.Runtime.GC.

(* Direct destruction of a GC-capable object takes a temporary root
   before the method call and marks it finalized only after the call.
   The cyclic collector's [start] does both before invoking the method. *)
Section Direct.
  Context `{Countable Id}.
  Implicit Types (w : finalizer_world Id) (x : Id).

  Definition eligible w x := armed w x ∧ last_root (graph w) (roots w) x = true.
  Definition enter w x :=
    FinalizerWorld (graph w) (roots w ⊎ {[+ x +]}) (finalizers w).
  Definition running w x := armed w x ∧ x ∈ roots w.
  Definition stamp w x :=
    FinalizerWorld (graph w) (roots w) (<[x := true]> (finalizers w)).
  Definition bit w x := GC.inspect GC.IsFinalized true (gc_header w x).

  Lemma entered w x : eligible w x -> running (enter w x) x.
  Proof.
    intros [Harmed _]. split; first done.
    rewrite /= gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. by right.
  Qed.

  Lemma active_once w x : running w x -> ¬eligible w x.
  Proof.
    intros [_ Hroot] [_ Hlast]. apply last_root_exact in Hlast as [Hfree _]. done.
  Qed.

  Lemma before w x : running w x -> bit w x = false.
  Proof.
    intros [Harmed _]. unfold armed in Harmed. rewrite /bit /gc_header Harmed.
    by destruct (graph w !! x) as [[d|]|].
  Qed.

  Lemma after w x : live (graph w) x -> bit (stamp w x) x = true.
  Proof.
    intros [d Hd]. by rewrite /bit /gc_header /stamp /= Hd lookup_insert_eq.
  Qed.

  Lemma once w x : ¬armed (stamp w x) x.
  Proof. apply already_called. by rewrite /called /= lookup_insert_eq. Qed.

  Lemma stamped w x : stamp (enter w x) x = start w x.
  Proof. done. Qed.

  Lemma net w x : finish (start w x) x = stamp w x.
  Proof. rewrite /start /finish /stamp /=. f_equal. multiset_solver. Qed.

  Theorem timing w x :
    eligible w x -> live (graph w) x ->
    bit (enter w x) x = false ∧ bit (start w x) x = true ∧
    bit (stamp (enter w x) x) x = true.
  Proof.
    intros He Hlive. split; first by apply before,entered.
    rewrite -stamped. split; by apply after.
  Qed.
End Direct.
