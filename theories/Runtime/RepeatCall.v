From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

Section Repeat.
  Context {W O E : Type}.
  Variable action : effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  (* The second invocation sees the world left by the first. Its
     answer survives release of the first result, while its world
     may still change during that release. *)
  Definition twice := chain action (λ x, cleanup release x action).

  Definition ready_again (valid : W -> Prop) w :=
    valid w /\ ∀ x mid, action w (Returned x) mid -> valid mid.

  Lemma first_failed w e mid :
    effect_at action w (Raised e) mid -> effect_at twice w (Raised e) mid.
  Proof. apply chain_error_at. Qed.

  Lemma second_finished w x mid out last after :
    effect_at action w (Returned x) mid -> effect_at action mid out last ->
    (∀ final, release x (pending out) last final <-> final = after) ->
    effect_at twice w out after.
  Proof.
    intros Hfirst Hnext Hrelease.
    eapply chain_success_at; first exact Hfirst.
    eapply cleanup_at; [exact Hnext|exact Hrelease].
  Qed.

  Definition no_change (_ : O) (_ : option E) (w after : W) := after = w.

  Theorem exact_pair w (run : W -> api_result O E * W) :
    (∀ current, effect_at action current (run current).1 (run current).2) ->
    (∀ x err last after, release x err last after <-> no_change x err last after) ->
    let reply := run w in
    let final := match reply.1 with Returned _ => run reply.2 | Raised _ => reply end in
    effect_at twice w final.1 final.2.
  Proof.
    intros Hex Hsame. pose proof (Hex w) as Hfirst.
    destruct (run w) as [[x|e] mid]; last by apply first_failed.
    eapply second_finished; [exact Hfirst|apply Hex|apply Hsame].
  Qed.
End Repeat.
