From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace FrameScopes Evaluation VectorArguments.
From SnakeEyes.Palladium Require Import EvaluationSetup EvaluationLease EvaluationVector.

Section Preparation.
  Context {W A R E : Type}.
  Variable drop : R -> option E -> W -> W -> Prop.

  Lemma temporary_ready obj (make : effect W A E) w a u :
    effect_at make w (Returned a) u ->
    effect_at (prepare_temporary drop obj make) w (Returned (obj,a)) u.
  Proof.
    intros H [[fn y]|e] t; rewrite /prepare_temporary.
    - rewrite H. split.
      + by intros [-> [[= ->] ->]].
      + by intros [[= -> ->] ->].
    - split; [intros (v & Hfail & _); by apply H in Hfail as [Hbad _]|by intros [Hbad _]].
  Qed.

  Lemma deferred_ready obj (setup : effect W (option A) E) w a u :
    effect_at setup w (Returned (Some a)) u ->
    effect_at (defer_release setup drop obj) w (Returned (Some (obj,a))) u.
  Proof.
    intros H [[[fn y]|]|e] t; rewrite /defer_release.
    - rewrite H. split.
      + by intros [-> [[= ->] ->]].
      + by intros [[= -> ->] ->].
    - split; [intros (v & Hfail & _); by apply H in Hfail as [Hbad _]|by intros [Hbad _]].
    - split; [intros (v & Hfail & _); by apply H in Hfail as [Hbad _]|by intros [Hbad _]].
  Qed.

  Lemma deferred_absent obj (setup : effect W (option A) E) w mid u :
    effect_at setup w (Returned None) mid ->
    (∀ after, drop obj None mid after <-> after = u) ->
    effect_at (defer_release setup drop obj) w (Returned None) u.
  Proof.
    intros H Hdrop [[[fn y]|]|e] t; rewrite /defer_release.
    - rewrite H. split; [by intros [_ [Hbad _]]|by intros [Hbad _]].
    - split.
      + intros (v & Hnone & Hd). apply H in Hnone as [_ ->]. by apply Hdrop in Hd.
      + intros [_ ->]. exists mid. split; [by apply H|by apply Hdrop].
    - split; [intros (v & Hfail & _); by apply H in Hfail as [Hbad _]|by intros [Hbad _]].
  Qed.
End Preparation.

Section Vector.
  Context {W A Id T : Type}.
  Variable engine : evaluator W A Id Id.
  Variable args : vector_args Id.
  Variable names : Id.
  Local Notation n := (length (vector_values args)).
  Local Notation pack := (populate engine names (vector_keys args) (vector_values args)).
  Variable start : effect W (option T) Id.

  Lemma vector_ready w allocated ready r u :
    (∀ ok t, reserve_vector engine n w ok t <-> ok = true ∧ t = allocated) ->
    (∀ t, pack allocated t <-> t = ready) ->
    effect_at start ready r u ->
    effect_at (vector_setup engine args names start) w r u.
  Proof.
    intros Hreserve Hpack Haction out t. split.
    - intros (ok & v & Hr & Hnext). apply Hreserve in Hr as [-> ->].
      destruct Hnext as (q & Hfill & Hrun). apply Hpack in Hfill as ->. by apply Haction.
    - intros [-> ->]. exists true,allocated. split; first by apply Hreserve.
      exists ready. split; [by apply Hpack|by apply Haction].
  Qed.

  Lemma vector_unavailable w allocated u :
    (∀ ok t, reserve_vector engine n w ok t <-> ok = false ∧ t = allocated) ->
    (∀ t, FrameScopes.release (frames engine) names None allocated t <-> t = u) ->
    effect_at (vector_setup engine args names start) w (Returned None) u.
  Proof.
    intros Hreserve Hdrop out t. split.
    - intros (ok & v & Hr & Hnext). apply Hreserve in Hr as [-> ->].
      destruct Hnext as (q & [-> ->] & Hd). by apply Hdrop in Hd.
    - intros [-> ->]. exists false,allocated. split; first by apply Hreserve.
      exists allocated. split; [done|by apply Hdrop].
  Qed.
End Vector.
