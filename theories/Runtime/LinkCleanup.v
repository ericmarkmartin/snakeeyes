From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Exception ExceptionFields.

Section Cleanup.
  Context {W O E : Type}.
  Variable m : field_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable k : link.
  Variable e : E.

  (* The reference received from the getter survives the clear. Any
     callback on releasing that reference starts in the setter's final
     world and can change the link again. *)
  Definition cleanup w err t :=
    exists mid, replace m (Link k) e None w err mid /\
      clear_effect (fun x => release x err) (linked m k w e) mid t.

  Lemma empty w err t :
    linked m k w e = None -> cleanup w err t ->
    commit m (Link k) e None w t.
  Proof.
    intros Hnull (mid & (installed & Hset & Hfield) & Hdrop).
    change (clear_effect (release_field m err) (linked m k w e) installed mid) in Hfield.
    rewrite Hnull in Hfield,Hdrop. simpl in Hfield,Hdrop. by subst.
  Qed.

  Lemma two_releases w err x t :
    linked m k w e = Some x -> cleanup w err t ->
    exists installed mid, commit m (Link k) e None w installed /\
      release_field m err x installed mid /\ release x err mid t.
  Proof.
    intros Hx (mid & (installed & Hset & Hfield) & Hdrop).
    change (clear_effect (release_field m err) (linked m k w e) installed mid) in Hfield.
    rewrite Hx in Hfield,Hdrop. exists installed,mid. by auto.
  Qed.

  Lemma remains_clear w err t :
    (forall x s u, release_field m err x s u -> linked m k s e = None ->
      linked m k u e = None) ->
    (forall x s u, release x err s u -> linked m k s e = None ->
      linked m k u e = None) ->
    cleanup w err t -> linked m k t e = None.
  Proof.
    intros Hlink Hdrop H.
    destruct (linked m k w e) as [x|] eqn:Hx.
    - destruct (two_releases _ _ _ _ Hx H) as (installed & mid & Hset & Hx1 & Hx2).
      apply (Hdrop _ _ _ Hx2), (Hlink _ _ _ Hx1). exact (proj1 (proj2 Hset)).
    - exact (proj1 (proj2 (empty _ _ _ Hx H))).
  Qed.
End Cleanup.
