From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Evaluation CacheProgram
  ExtendedStages ExtendedProgram ExtendedScene ExtendedTrace.
From SnakeEyes.Iris Require Import Ownership ExtendedInputs ExtendedExample.
From SnakeEyes.CAPI Require Import Reference Evaluation.
From SnakeEyes.Examples.Evaluation Require Import Code Proof Extended.

(* Restrict the service to the matching scene and checked array counts.
   Each case uses the actual values and aliases selected by the scene. *)
Definition permitted (w : world scene nat) (x : request nat) :=
  x = ExtendedScene.input (mode w.1) ∧ safe_counts (max_int i32) x.2.

Lemma allowed k rs : permitted (initial k,rs) (ExtendedScene.input k).
Proof.
  split; first done. destruct k; rewrite /safe_counts; vm_compute; repeat split; congruence.
Qed.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation callbacks := ExtendedScene.services.
  Local Notation p := (ExtendedProgram.public callbacks).
  Local Notation q := (ExtendedProgram.counted callbacks).
  Local Notation calls := (Extended.services q permitted runtime receiver owned client api).
  Local Notation input arg k := (extended_input receiver arg env (params k)).
  Local Notation initial_roots k := (occurrences (ExtendedScene.input k)).

  Theorem wp_case arg k rs :
    calls -∗ input arg k -∗ runtime (initial k,rs) None -∗
    WP call_extended client arg {{ v,input arg k ∗
      optional_ref owned (encode_result id None (result k)).1 v ∗
      runtime (final k,final_roots k rs) (error k) }}.
  Proof.
    iIntros "Hsvc Harg Hw".
    iApply (Extended.wp_outcome p q permitted runtime receiver owned client api
      arg env (params k) (initial k) rs (result k) (final k)
      (linked callbacks) (allowed k rs) with "Hsvc Harg Hw").
    intros r u H. apply (run_ok callbacks (ExtendedScene.input k) (initial k)) in H.
    by rewrite schedule in H.
  Qed.

  (* The two calls return the same C sentinel. Only argument rejection
     leaves an exception in the indicator. Neither issues a result root. *)
  Theorem wp_duplicate arg rs :
    calls -∗ input arg Duplicate -∗ runtime (initial Duplicate,rs) None -∗
    WP call_extended client arg {{ v,input arg Duplicate ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final Duplicate,rs) (Some EvalScene.arity_error) }}.
  Proof. exact (wp_case arg Duplicate rs). Qed.

  Theorem wp_no_storage arg rs :
    calls -∗ input arg NoStorage -∗ runtime (initial NoStorage,rs) None -∗
    WP call_extended client arg {{ v,input arg NoStorage ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final NoStorage,rs) None }}.
  Proof. exact (wp_case arg NoStorage rs). Qed.

  Theorem wp_body_error arg rs :
    calls -∗ input arg BodyError -∗ runtime (initial BodyError,rs) None -∗
    WP call_extended client arg {{ v,input arg BodyError ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final BodyError,rs) (Some EvalScene.body_error) }}.
  Proof. exact (wp_case arg BodyError rs). Qed.

  Theorem wp_alias arg rs :
    calls -∗ input arg Aliases -∗ runtime (initial Aliases,rs) None -∗
    WP call_extended client arg {{ v,input arg Aliases ∗ optional_ref owned (Some value) v ∗
      runtime (final Aliases,rs ⊎ {[+ value +]}) None }}.
  Proof. exact (wp_case arg Aliases rs). Qed.

  Theorem wp_return_defaults arg rs :
    calls -∗ input arg ReturnDefaults -∗ runtime (initial ReturnDefaults,rs) None -∗
    WP call_extended client arg {{ v,input arg ReturnDefaults ∗
      optional_ref owned (Some defaults_tuple) v ∗
      runtime (final ReturnDefaults,rs ⊎ {[+ defaults_tuple +]}) None }}.
  Proof. exact (wp_case arg ReturnDefaults rs). Qed.

  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.

  (* An independent graph witness starts with one loan per populated
     slot. The client sees the exact same multiset and API outcome. *)
  Theorem wp_graph arg k :
    calls -∗ input arg k -∗ runtime (initial k,initial_roots k) None -∗
    WP call_extended client arg {{ v,input arg k ∗
      optional_ref owned (encode_result id None (result k)).1 v ∗
      runtime (final k,final_roots k (initial_roots k)) (error k) ∗ retained k }}.
  Proof.
    iIntros "Hsvc Harg Hw". iMod (ExtendedExample.run k) as "Hgraph".
    iPoseProof (wp_case arg k (initial_roots k) with "Hsvc Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ $]]". by iFrame.
  Qed.

  Corollary wp_duplicate_five arg :
    let rs := initial_roots Duplicate in
    calls -∗ input arg Duplicate -∗ runtime (initial Duplicate,rs) None -∗
    WP call_extended client arg {{ v,input arg Duplicate ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (final Duplicate,rs) (Some EvalScene.arity_error) ∗
      ⌜multiplicity value rs = 5%nat⌝ ∗ retained Duplicate }}.
  Proof.
    iIntros (rs) "Hsvc Harg Hw".
    iPoseProof (wp_graph arg Duplicate with "Hsvc Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ [$ Hgraph]]]".
    iFrame "Hgraph". iPureIntro. by apply five_inputs.
  Qed.
End Clients.
