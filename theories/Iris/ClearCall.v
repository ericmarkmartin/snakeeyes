From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Iris Require Import CollectionCall.

(* Keep the final world of the first operation explicit. The second
   operation can succeed or fail after observing the updated receiver. *)
Section Exact.
  Context {W O E : Type}.
  Variable next : O -> effect W O E.
  Variable clear : O -> W -> W -> Prop.

  Lemma cleared_at x w mid out last :
    (forall after, clear x w after <-> after = mid) ->
    effect_at (next x) mid out last ->
    effect_at (cleared next clear x) w out last.
  Proof.
    intros Hclear Hnext r final. split.
    - intros (after & Hstep & Hcall). apply Hclear in Hstep. subst after.
      apply Hnext. exact Hcall.
    - intros [-> ->]. exists mid. split.
      + apply Hclear. reflexivity.
      + apply Hnext. split; reflexivity.
  Qed.
End Exact.
