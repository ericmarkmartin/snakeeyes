From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors Effects Evaluation FrameScopes
  RequiredResult CheckedEvaluation EvalScene ExtendedScene ExtendedTrace ExtendedLayout.
From SnakeEyes.CAPI Require Import Reference Errors Exception OptionalObject
  Evaluation CheckedEvaluation.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.
Require SnakeEyes.Examples.Evaluation.Failure.

Section Scene.
  Context `{!refinedcG Σ}.
  Variable scopes : FrameScopes.scopes scene unit nat nat.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable indicator : scene -> nat -> loc.
  Variable errors : error_model scene nat nat.
  Variable client api probe report : loc.
  Local Notation model := (ExtendedLayout.model scopes).
  Local Notation missing := (set_builtin errors NoMemory).
  Local Notation args arg k := (extended_input receiver arg env (params k)).

  Definition entries : iProp Σ :=
    (fntbl_entry client (impl_client_checked_extended report probe api) ∗
      extended_api model runtime receiver owned api ∗
      occurred_spec runtime indicator probe ∗ builtin_spec errors runtime NoMemory report ∗
      test_objects owned ∗ test_indicator runtime indicator)%I.

  Lemma wp_case arg k :
    entries -∗ args arg k -∗ runtime (initial k) None -∗
    WP call_extended client arg {{ v,args arg k ∗
      object_post runtime owned (checked model missing env (params k) (initial k)) v }}.
  Proof.
    iIntros "(Hfn & Hapi & Hprobe & Hreport & Htest & Hind) Harg Hw".
    iPoseProof (wp_checked_extended model runtime receiver owned indicator errors
      client api probe report with "Hfn Hapi Hprobe Hreport Htest Hind") as "Hclient".
    by iApply (wp_call_checked runtime receiver owned missing model client arg env (params k)
      (initial k) (accepts scopes _ _) (proj2 (Failure.allowed k ∅)) with "Hclient Harg Hw").
  Qed.

  Lemma wp_unchanged arg k out :
    result k = match out with Returned x => Returned (Some x) | Raised e => Raised e end ->
    entries -∗ args arg k -∗ runtime (initial k) None -∗
    WP call_extended client arg {{ v,args arg k ∗
      new_ref_result runtime owned out (final k) v }}.
  Proof.
    iIntros (Hknown) "Hentry Harg Hw".
    iPoseProof (wp_case arg k with "Hentry Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r u Hr) "H".
    have Hstep := unchanged (eval_extended model env (params k)) missing
      (initial k) out (final k).
    have Honly : r = out ∧ u = final k.
    { apply Hstep; last exact Hr. intros z t Hz.
      rewrite -Hknown. by apply (ExtendedLayout.exit scopes k). }
    by destruct Honly as [-> ->].
  Qed.

  Theorem wp_duplicate arg :
    entries -∗ args arg Duplicate -∗ runtime (initial Duplicate) None -∗
    WP call_extended client arg {{ v,args arg Duplicate ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final Duplicate) (Some arity_error) }}.
  Proof. exact (wp_unchanged arg Duplicate (Raised arity_error) eq_refl). Qed.

  Theorem wp_alias arg :
    entries -∗ args arg Aliases -∗ runtime (initial Aliases) None -∗
    WP call_extended client arg {{ v,args arg Aliases ∗
      new_ref_result runtime owned (Returned ExtendedScene.value) (final Aliases) v }}.
  Proof. exact (wp_unchanged arg Aliases (Returned ExtendedScene.value) eq_refl). Qed.

  (* The storage failure yields no pending error. The reporter starts in
     the state after both tuple releases, with the indicator still clear. *)
  Theorem wp_report arg :
    entries -∗ args arg NoStorage -∗ runtime (initial NoStorage) None -∗
    WP call_extended client arg {{ v,args arg NoStorage ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ raised_post runtime (missing (final NoStorage)) }}.
  Proof.
    iIntros "Hentry Harg Hw".
    iPoseProof (wp_case arg NoStorage with "Hentry Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r u Hr) "H".
    destruct (repaired (eval_extended model env (params NoStorage)) missing
      (initial NoStorage) (final NoStorage) (λ z t,proj1 (ExtendedLayout.exit scopes NoStorage z t))
      r u Hr) as (e & -> & Hmissing).
    iDestruct "H" as "[$ Hw]". iExists e,u. by iFrame.
  Qed.
End Scene.
