From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ImportExecution ByteExecution.
From SnakeEyes.Iris Require Import Contract Effects ImportExecution ByteBinding.
From SnakeEyes.CAPI Require Import CString Reference ObjectCall AsciiConversion ImportExecution.

Section Execution.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition compact form api :=
    spec p valid runtime receiver name optional_cstring_fraction form
      (object_binding owned (bytes_call form api)).

  Lemma wp_run form api n h src cp key co source cached w :
    valid w co -> allows form source cached ->
    compact form api -∗ name n key -∗ receiver h co -∗
    optional_cstring_fraction src source -∗ optional_cstring_fraction cp cached -∗
    runtime w None -∗
    WP bytes_call form api (n,h,src,cp) {{ v,
      (name n key ∗ receiver h co ∗ optional_cstring_fraction src source ∗
        optional_cstring_fraction cp cached) ∗
      object_post runtime owned (execute p (key,co,source,cached) w) v }}.
  Proof.
    iIntros (Hvalid Ha) "#Hapi Hn Hh Hsrc Hcp Hw".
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

  Theorem bytes_equiv form api :
    bytes_api m runtime receiver owned form api ⊣⊢
    compact (project m) (suitable m) runtime receiver owned form api.
  Proof. apply project_equiv. Qed.

  Theorem specialize p valid form api :
    compatible p (project m) -> (∀ w co,suitable m w co -> valid w co) ->
    compact p valid runtime receiver owned form api -∗ bytes_api m runtime receiver owned form api.
  Proof. apply ByteBinding.specialize. Qed.
End Projection.
