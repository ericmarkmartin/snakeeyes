From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

Section TemporaryKey.
  Context {W I O K A E : Type}.
  Variable allowed : W -> O -> K -> Prop.
  Variable first : I -> effect W O E.
  Variable next : O -> K -> effect W A E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition ready input key w :=
    forall x mid, first input w (Returned x) mid -> allowed mid x key.

  Definition temporary_key input key :=
    chain (first input) (fun x => cleanup release x (next x key)).

  (* Even an exceptional second call must release the temporary.
     The cleanup relation can observe the pending exception. *)
  Lemma checked_at input key w x mid out last after :
    effect_at (first input) w (Returned x) mid -> allowed mid x key ->
    effect_at (next x key) mid out last ->
    (forall final, release x (pending out) last final <-> final = after) ->
    ready input key w /\ effect_at (temporary_key input key) w out after.
  Proof.
    intros Hmake Hallowed Hnext Hrelease. split.
    - intros y before Hfirst. apply Hmake in Hfirst as [[= ->] ->]. exact Hallowed.
    - eapply chain_success_at; first exact Hmake.
      eapply cleanup_at; [exact Hnext|exact Hrelease].
  Qed.

  Lemma first_failed input key w e after :
    effect_at (first input) w (Raised e) after ->
    ready input key w /\ effect_at (temporary_key input key) w (Raised e) after.
  Proof.
    intros Hmake. split.
    - intros x mid Hfirst. apply Hmake in Hfirst as [He _]. discriminate.
    - by eapply chain_error_at.
  Qed.

  (* No determinacy is needed to expose what ran. A failure after
     construction retains both the lookup and finalizer effects. *)
  Lemma failed_at input key w e after :
    temporary_key input key w (Raised e) after <->
      first input w (Raised e) after \/
      exists x mid last, first input w (Returned x) mid /\
        next x key mid (Raised e) last /\ release x (Some e) last after.
  Proof.
    split.
    - intros ([x|err] & mid & Hfirst & Hrest).
      + destruct Hrest as (last & Hrun & Hdrop). right. by exists x,mid,last.
      + destruct Hrest as [[= ->] ->]. by left.
    - intros [Hfirst|(x & mid & last & Hfirst & Hrun & Hdrop)].
      + by exists (Raised e),after.
      + exists (Returned x),mid. split; first done. by exists last.
  Qed.
End TemporaryKey.
