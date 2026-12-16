From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Exception.

Section Saved.
  Context {W A E : Type}.
  Variable release : option E -> E -> W -> W -> Prop.
  Variable action : effect W A E.

  (* Take the original indicator, run with a clear indicator, and put
     the saved reference back. The release of a temporary error observes
     the saved indicator, including when it is empty. *)
  Definition preserving (saved : option E) (w after : W) :=
    exists out mid, action w out mid /\ clear_effect (release saved) (pending out) mid after.

  Lemma cases saved w after :
    preserving saved w after <->
    (exists x, action w (Returned x) after) \/
    (exists e mid, action w (Raised e) mid /\ release saved e mid after).
  Proof.
    split.
    - intros [[x|e] [mid [Hrun Hfinish]]].
      + cbn in Hfinish. subst after. left. now exists x.
      + right. now exists e, mid.
    - intros [[x Hrun]|[e [mid [Hrun Hdrop]]]].
      + exists (Returned x),after. split; [assumption|reflexivity].
      + now exists (Raised e),mid.
  Qed.

  Lemma restored_at saved w result mid :
    effect_at action w result mid ->
    forall after, preserving saved w after <->
      clear_effect (release saved) (pending result) mid after.
  Proof.
    intros Hrun after. split.
    - intros [out [ready [H Hdrop]]]. apply Hrun in H as [-> ->]. exact Hdrop.
    - intros Hdrop. exists result,mid. split; [now apply Hrun|assumption].
  Qed.
End Saved.
