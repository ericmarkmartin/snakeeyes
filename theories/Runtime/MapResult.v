From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* A pure projection of a successful reply. Neither the final world
   nor a pending exception is altered by the projection. *)
Section Map.
  Context {W A B E : Type}.
  Variable f : A -> B.
  Definition map_result (answer : api_result A E) : api_result B E :=
    match answer with Returned x => Returned (f x) | Raised e => Raised e end.
  Variable action : effect W A E.
  Definition map_effect := chain action (fun x => succeed (f x)).

  Lemma mapped w out after :
    map_effect w out after <-> exists reply, action w reply after /\ out = map_result reply.
  Proof.
    split.
    - intros ([x|e] & mid & Hstep & [-> ->]); [by exists (Returned x)|by exists (Raised e)].
    - intros (r & Hstep & ->). exists r,after. by destruct r.
  Qed.

  Lemma mapped_success w value after :
    map_effect w (Returned value) after <->
    exists v, action w (Returned v) after /\ value = f v.
  Proof.
    rewrite mapped. split.
    - intros ([v|e] & H & Heq); last discriminate. injection Heq as ->. by exists v.
    - intros (v & H & ->). by exists (Returned v).
  Qed.

  Lemma mapped_failure w e after :
    map_effect w (Raised e) after <-> action w (Raised e) after.
  Proof.
    rewrite mapped. split.
    - intros ([v|err] & H & Heq); first discriminate. by injection Heq as ->.
    - intros H. by exists (Raised e).
  Qed.

  Lemma map_at w out after :
    effect_at action w out after -> effect_at map_effect w (map_result out) after.
  Proof.
    intros Hstep reply last. rewrite mapped. split.
    - intros (v & H & ->). by apply Hstep in H as [-> ->].
    - intros [-> ->]. exists out. split; last done. by apply Hstep.
  Qed.
End Map.
