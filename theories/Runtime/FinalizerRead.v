From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects GC Finalizers DirectFinalization.

(* Observations during an interval in which the selected instances
   participate in GC and stay tracked. A general tp_is_gc hook can have
   effects. This profile specializes the read-only branch. *)
Section Observation.
  Context `{Countable Id}.
  Implicit Types (w : finalizer_world Id) (x : Id).

  Definition model : gc_model (finalizer_world Id) Id := {|
    header := gc_header;
    protocol := λ _ s b t,b = true ∧ t = s;
    relink := λ _ _ _ _,False;
    dispose := λ _ _ _,False
  |}.

  Definition value field w x := inspect field true (gc_header w x).

  Lemma exact_read field x s b t :
    observe model field x s b t ↔ b = value field (payload s) x ∧ t = s.
  Proof.
    split.
    - apply (observe_known model field x s b t true (gc_header (payload s) x)); done.
    - intros [-> ->]. by exists true.
  Qed.

  Lemma tracked_live w x : live (graph w) x -> value IsTracked w x = true.
  Proof. intros [d Hd]. by rewrite /value /gc_header Hd. Qed.

  Lemma marked_live w x :
    live (graph w) x -> (value IsFinalized w x = true ↔ called w x).
  Proof.
    intros [d Hd]. rewrite /value /gc_header Hd /called /=.
    by destruct (finalizers w !! x) as [[|]|].
  Qed.

  Lemma read_armed w x : armed w x -> value IsFinalized w x = false.
  Proof.
    intros Hx. unfold armed in Hx. rewrite /value /gc_header Hx.
    by destruct (graph w !! x) as [[d|]|].
  Qed.

  Lemma direct w x :
    eligible w x -> live (graph w) x ->
    value IsFinalized (enter w x) x = false ∧
    value IsFinalized (stamp (enter w x) x) x = true.
  Proof.
    intros Hentry Hlive. destruct (timing _ _ Hentry Hlive) as [Hbefore [_ Hafter]].
    by split.
  Qed.

  Lemma cyclic w x :
    live (graph w) x -> value IsFinalized (start w x) x = true.
  Proof.
    intros Hx. apply (proj2 (marked_live (start w x) x Hx)).
    exact (proj1 (start_protected w x)).
  Qed.
End Observation.
