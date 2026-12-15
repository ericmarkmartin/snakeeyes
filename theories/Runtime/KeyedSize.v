From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length ContainerSize.

(* The payload is read only after a successful update, in the world
   delivered by the update. A callback can change the container before
   the size is measured. *)
Section Measure.
  Context {W O K A E : Type} {maximum : Z}.
  Variable view : container_view W O maximum.
  Variable kind : container_kind.
  Variable action : O -> K -> effect W A E.

  Definition measurable x key w :=
    forall reply after, action x key w (Returned reply) after ->
      exists n, view kind after x = Some n.

  Definition measure x key : effect W (length_value maximum) E := fun w out after =>
    match out with
    | Returned n => (exists reply, action x key w (Returned reply) after) /\
        view kind after x = Some n
    | Raised e => action x key w (Raised e) after
    end.

  Lemma measure_at x key w reply after n :
    effect_at (action x key) w (Returned reply) after -> view kind after x = Some n ->
    measurable x key w /\ effect_at (measure x key) w (Returned n) after.
  Proof.
    intros Hstep Hview. split.
    - intros result last Hrun. apply Hstep in Hrun as [_ ->]. by exists n.
    - intros [length|e] last; simpl.
      + split.
        * intros [[result Hrun] Hlength]. apply Hstep in Hrun as [_ ->].
          rewrite Hview in Hlength. by injection Hlength as ->.
        * intros [[= ->] ->]. split; last done. exists reply. by apply Hstep.
      + rewrite Hstep. split; intros [He _]; discriminate.
  Qed.

  Lemma measure_error x key w e after :
    effect_at (action x key) w (Raised e) after ->
    measurable x key w /\ effect_at (measure x key) w (Raised e) after.
  Proof.
    intros Hstep. split.
    - intros result last Hrun. apply Hstep in Hrun as [He _]. discriminate.
    - intros [length|err] last; simpl.
      + split; last by intros [He _]; discriminate.
        intros [[reply Hrun] _]. apply Hstep in Hrun as [He _]. discriminate.
      + rewrite Hstep. split; intros [[= ->] ->]; done.
  Qed.
End Measure.
