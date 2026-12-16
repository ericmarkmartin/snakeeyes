From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage.

Section Stored.
  Context `{Countable Id} {E : Type}.
  Variable hooks : weak_hooks Id E.
  Implicit Types (w made seen : weak_world Id) (ref obj : Id).

  (* Unlike a target occurrence, a protected weak-reference record
     remains readable when the temporary module root is dropped. *)
  Definition bare_link w ref obj :=
    links w !! ref = Some (WeakRef, obj) ∧
    ∃ d, object_at (weak_heap w) ref d ∧ hd_error (extra_edges d) = None.

  Lemma link_created w ref obj made :
    make_weak (stored_weak hooks) WeakRef obj None w (Returned ref) made ->
    bare_link made ref obj.
  Proof.
    intros [_ [_ Hview]]. simpl in Hview.
    unfold inspect_weak in Hview.
    destruct (links made !! ref) as [[k y]|] eqn:Hl; last discriminate.
    destruct (weak_heap made !! ref) as [[d|]|] eqn:Hd; try discriminate.
    injection Hview as -> Hy Hlistener. apply weak_target_exact in Hy as [-> _].
    split; first done. by exists d.
  Qed.

  Lemma bare_view w ref obj :
    bare_link w ref obj ->
    inspect_weak w ref = Some (WeakEntry WeakRef (weak_target (weak_heap w) obj) None).
  Proof.
    intros [Hl (d & Hd & Hlistener)].
    by rewrite (inspect_known _ _ _ _ _ Hl Hd) Hlistener.
  Qed.

  (* A tombstone changes all weak-target reads immediately, without
     removing any of the historical associations from the registry. *)
  Definition expire w obj := WeakWorld (<[obj := None]> (weak_heap w)) (links w).

  (* A record of actual make and acquire operations. Both successful
     creation paths, including reuse of an existing weakref, fit here. *)
  Definition transfer w made seen ref obj result :=
    make_weak (stored_weak hooks) WeakRef obj None w (Returned ref) made ∧
    bare_link seen ref obj ∧
    read_weak (stored_weak hooks) AcquireTarget ref seen (Returned result) seen.

  Lemma transfer_exact w made seen ref obj result :
    transfer w made seen ref obj result ->
    result = weak_target (weak_heap seen) obj.
  Proof.
    intros [_ [Hb Hread]]. rewrite /read_weak /= (bare_view _ _ _ Hb) /= in Hread.
    by destruct Hread as [[= ->] _].
  Qed.

  Lemma transfer_live w made seen ref obj target :
    transfer w made seen ref obj (Some target) ->
    obj = target ∧ live (weak_heap seen) obj.
  Proof.
    intros Hs. apply weak_target_exact. symmetry. exact (transfer_exact _ _ _ _ _ _ Hs).
  Qed.

End Stored.

Section Plain.
  Context `{Countable Id} {E : Type}.
  Variable hooks : weak_hooks Id E.

  (* Allocating or reusing a weak reference to an ordinary object
     keeps that object outside the weak-reference registry. *)
  Lemma creation_plain w obj ref made :
    links w !! obj = None ->
    make_weak (stored_weak hooks) WeakRef obj None w (Returned ref) made ->
    links made !! obj = None ∧ live (weak_heap made) obj.
  Proof.
    intros Hordinary [Hmake [_ Hview]]. split.
    - destruct Hmake as [(Hnew & _ & _ & [d Hd] & _ & ->)|(_ & _ & ->)]; last done.
      have Hne : ref ≠ obj.
      { intros ->. rewrite /object_at Hnew in Hd. discriminate. }
      by rewrite /= lookup_insert_ne.
    - exact (inspected_live made ref _ obj Hview eq_refl).
  Qed.
End Plain.
