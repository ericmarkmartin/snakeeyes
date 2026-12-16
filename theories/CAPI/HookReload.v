From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ImportHooks HookReload.
From SnakeEyes.Iris Require Import Contract UnaryRefinement.
From SnakeEyes.CAPI Require Import Unary ObjectCall ImportHooks.

Section Reload.
  Context `{!refinedcG Σ} {W A O P E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition reload_entry p api :=
    unary_spec runtime receiver (reload p) (object_binding owned (call_ptr api)).

  Variable m : hooks W A O P E.
  Lemma projected_reload api :
    reload_api m runtime receiver owned api ⊣⊢ reload_entry (project m) api.
  Proof. reflexivity. Qed.

  Lemma refine_reload p api :
    compatible p (project m) ->
    reload_entry p api -∗ reload_api m runtime receiver owned api.
  Proof.
    intros Hfits. apply (unary_refines runtime receiver (reload p) (reload (project m))).
    exact (λ x,refines_reload _ _ x Hfits).
  Qed.
End Reload.
