From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PathHooks.
From SnakeEyes.Iris Require Import Contract PathHooks.
From SnakeEyes.CAPI Require Import Unary Reference ObjectCall.

Section Hooks.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : hook_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition importer_api api :=
    importer_spec m runtime receiver (object_binding owned (call_ptr api)).

  Lemma wp_cached api p path w obj :
    stable_hit m path w obj ->
    importer_api api -∗ receiver p path -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p path ∗ optional_ref owned (Some obj) v ∗ runtime w None }}.
  Proof.
    iIntros (Hhit) "Hapi Hp Hw".
    iPoseProof (run_cached m runtime receiver (object_binding owned (call_ptr api))
      p path w obj Hhit with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out) "[Href (-> & $ & $)]".
    done.
  Qed.
End Hooks.
