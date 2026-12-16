From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Effects Modules WeakStorage WeakHandoff
  ImportCache CacheBorrow CacheRelease CacheBytes.

Section Names.
  Context `{Countable Id} {P E : Type}.
  Variable m : cache (weak_world Id) Id P E.
  Variable hooks : weak_hooks Id E.
  Variable dies : weak_world Id -> Id -> bool.
  Hypothesis Hweak : weak_ops m = stored_weak hooks.
  Hypothesis Hdrop : follows dies m.
  Implicit Types (w : weak_world Id) (name obj : Id).
  Local Notation alive := (λ (w : weak_world Id) x, live (weak_heap w) x).

  Lemma settle_other w name obj :
    name ≠ obj -> alive w obj -> alive (settle dies w name) obj.
  Proof.
    intros Hne Hlive. unfold settle. destruct (links w !! name); first done.
    destruct (dies w name); last done. destruct Hlive as [d Hd]. exists d.
    by rewrite /object_at /= lookup_insert_ne.
  Qed.

  (* The final release of a successful borrow already used the
     target's decision. This also covers logical name/result aliases
     without assuming that two inputs denote distinct handles. *)
  Lemma settled_success w name obj built :
    add_module m name w (Returned obj) built -> settle dies built obj = built.
  Proof.
    intros Hadd.
    have Hlive := settled_add dies hooks m Hweak Hdrop name w obj built Hadd.
    apply chain_returned in Hadd as (x & mid & _ & Hborrow).
    apply (borrow_success _ _ _ _ _ (settled_tracks dies hooks m Hweak Hdrop))
      in Hborrow as [-> (closed & _ & Hrelease)].
    apply Hdrop in Hrelease. subst built.
    have Heq := settle_survived dies closed x Hlive. by rewrite Heq.
  Qed.

  Theorem settled_name_release : safe_name_release m alive.
  Proof.
    intros bytes w name decoded obj built after _ Hadd Hlive Hrelease.
    apply Hdrop in Hrelease. subst after.
    destruct (decide (name = obj)) as [->|Hne]; last by apply settle_other.
    by rewrite (settled_success _ _ _ _ Hadd).
  Qed.

  Corollary settled_bytes bytes w obj after :
    add_bytes m false bytes w (Returned obj) after -> alive after obj.
  Proof.
    exact (valid_bytes m alive bytes w obj after
      (settled_tracks dies hooks m Hweak Hdrop)
      (settled_retained dies hooks m Hweak Hdrop) settled_name_release).
  Qed.
End Names.
