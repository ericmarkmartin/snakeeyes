From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ImportExecution ModuleMetadata.
From SnakeEyes.Iris Require Import Contract Effects ExecBinding.
From SnakeEyes.CAPI Require Import Reference ObjectCall ImportExecution.

Section Execution.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition compact api :=
    spec p valid runtime receiver (live_argument receiver) (object_binding owned (object_call api)).

  Lemma wp_run api n h src cp key co path cached w :
    valid w co ->
    compact api -∗ receiver n key -∗ receiver h co -∗
    live_argument receiver src path -∗ live_argument receiver cp cached -∗ runtime w None -∗
    WP object_call api (n,h,src,cp) {{ v,
      (receiver n key ∗ receiver h co ∗ live_argument receiver src path ∗
        live_argument receiver cp cached) ∗
      object_post runtime owned (execute p (key,co,path,cached) w) v }}.
  Proof.
    iIntros (Hvalid) "#Hapi Hn Hh Hsrc Hcp Hw".
    rewrite object_resources_equiv.
    by iApply ("Hapi" with "[//] Hn Hh Hsrc Hcp Hw").
  Qed.
End Execution.

Section Projection.
  Context `{!refinedcG Σ}.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Theorem object_equiv api :
    object_api m runtime receiver owned api ⊣⊢
    compact (project m) (suitable m) runtime receiver owned api.
  Proof. apply project_equiv. Qed.

  Theorem specialize p valid api :
    compatible p (project m) -> (∀ w co,suitable m w co -> valid w co) ->
    compact p valid runtime receiver owned api -∗ object_api m runtime receiver owned api.
  Proof. apply ExecBinding.specialize. Qed.
End Projection.
