From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* A diagnostic replaces only the failure of the initial acquisition.
   The replacement itself can allocate, reenter the runtime, or fail,
   so the relation describes both its final exception and its world. *)
Section Acquisition.
  Context {W O E : Type}.
  Variable get : O -> effect W O E.
  Variable matches : E -> bool.
  Variable diagnose : O -> E -> W -> E -> W -> Prop.

  Definition diagnosed x (result : api_result O E) : effect W O E :=
    match result with
    | Returned it => succeed it
    | Raised e => if matches e then reject (diagnose x e)
                  else λ w out after, out = Raised e /\ after = w
    end.

  Definition checked_get x : effect W O E := λ w out after,
    exists raw mid, get x w raw mid /\ diagnosed x raw mid out after.

  Lemma checked_returned x w it after :
    checked_get x w (Returned it) after <-> get x w (Returned it) after.
  Proof.
    split; last by intros Hget; exists (Returned it), after.
    intros ([v|e] & mid & Hget & Hstep).
    - destruct Hstep as [He ->]. by injection He as ->.
    - rewrite /diagnosed in Hstep. destruct (matches e);
        [destruct Hstep as (err & He & _)|destruct Hstep as [He _]]; discriminate.
  Qed.

  Lemma checked_raised x w e after :
    checked_get x w (Raised e) after <->
    (get x w (Raised e) after /\ matches e = false) \/
    (exists original mid, get x w (Raised original) mid /\
      matches original = true /\ diagnose x original mid e after).
  Proof.
    split.
    - intros ([v|original] & mid & Hget & Hstep).
      + destruct Hstep as [He _]. discriminate.
      + rewrite /diagnosed in Hstep. destruct (matches original) eqn:Htype.
        * destruct Hstep as (err & He & Hfail). injection He as <-.
          right. by exists original, mid.
        * destruct Hstep as [He ->]. injection He as <-. by left.
    - intros [[Hget Htype]|(original & mid & Hget & Htype & Hfail)].
      + exists (Raised e), after. split; first done. by rewrite /diagnosed Htype.
      + exists (Raised original), mid. split; first done.
        rewrite /diagnosed Htype. by exists e.
  Qed.

  Lemma checked_at x w it mid :
    effect_at (get x) w (Returned it) mid ->
    effect_at (checked_get x) w (Returned it) mid.
  Proof.
    intros Hget [y|e] after.
    - rewrite checked_returned. apply Hget.
    - rewrite checked_raised. split; last by intros [He _]; discriminate.
      intros [[H _]|(original & next & H & _)]; apply Hget in H as [He _]; discriminate.
  Qed.

  Lemma preserved_at x w e mid :
    effect_at (get x) w (Raised e) mid -> matches e = false ->
    effect_at (checked_get x) w (Raised e) mid.
  Proof.
    intros Hget Hmiss r after. split.
    - intros (raw & next & Hraw & Hstep). apply Hget in Hraw as [-> ->].
      by rewrite /diagnosed Hmiss in Hstep.
    - intros [-> ->]. apply checked_raised. left. split; last done. by apply Hget.
  Qed.

  Lemma replaced_at x w e mid err last :
    effect_at (get x) w (Raised e) mid -> matches e = true ->
    (forall reason after, diagnose x e mid reason after <-> reason = err /\ after = last) ->
    effect_at (checked_get x) w (Raised err) last.
  Proof.
    intros Hget Hhit Hreplace r after. split.
    - intros (raw & next & Hraw & Hstep). apply Hget in Hraw as [-> ->].
      rewrite /diagnosed Hhit in Hstep. destruct Hstep as (reason & -> & H).
      by apply Hreplace in H as [-> ->].
    - intros [-> ->]. apply checked_raised. right. exists e,mid.
      split; first by apply Hget. split; last by apply Hreplace. done.
  Qed.
End Acquisition.
