From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Objects Tracing EdgeTransfer LastRoot WeakStorage WeakHandoff.

Section Detach.
  Context `{Countable Id}.
  Implicit Types (w : weak_world Id) (rs : gmultiset Id) (obj : Id).

  Definition unlink w src d pre post :=
    WeakWorld (EdgeTransfer.detached (weak_heap w) src d pre post) (links w).

  (* An immediate, non-resurrecting release profile. The argument
     multiset excludes the occurrence being consumed. Cycles and
     further processing of the retired object's contents are separate. *)
  Definition discharge w rs obj :=
    if last_root (weak_heap w) rs obj then expire w obj else w.

  Lemma discharge_kept w rs obj :
    last_root (weak_heap w) rs obj = false -> discharge w rs obj = w.
  Proof. intros Hkeep. by rewrite /discharge Hkeep. Qed.

  Lemma discharge_last w rs obj :
    last_root (weak_heap w) rs obj = true ->
    discharge w rs obj = expire w obj ∧ ¬ reaches (weak_heap w) rs obj.
  Proof.
    intros Hlast. split; first by rewrite /discharge Hlast.
    by apply last_unreachable.
  Qed.

  Lemma discharge_seen w rs obj :
    reaches (weak_heap w) rs obj -> discharge w rs obj = w.
  Proof.
    intros Hpath. apply discharge_kept.
    destruct (last_root (weak_heap w) rs obj) eqn:Htest; last done.
    by exfalso; apply (last_unreachable _ _ _ Htest).
  Qed.

  Lemma duplicate_kept w src d pre post rs obj :
    obj ∈ pre ++ post ->
    discharge (unlink w src d pre post) rs obj = unlink w src d pre post.
  Proof. intros Hdupe. apply discharge_kept. by apply duplicate_remains. Qed.
End Detach.
