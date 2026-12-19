From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Objects Tracing Effects EffectProgram
  CacheProgram HookFetch EvalScene ExtendedScene ExtendedTrace ExtendedProgram
  CheckedTrace ReplyRoots.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition
  RegisteredReply RegisteredResult RequiredResult CheckedExample CaptureSweep CheckedSweep.
From SnakeEyes.CAPI Require Import Binding Reference Exception OptionalObject
  Evaluation ExtendedBinding HandleTable HandleDrop GraphStatus CountedReply.
From SnakeEyes.Examples.Evaluation Require Import Code.
Require SnakeEyes.Examples.Evaluation.Failure SnakeEyes.Examples.Evaluation.CheckedLedger.

Section Graph.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable indicator : world scene nat -> nat -> loc.
  Variable client api probe report : loc.
  Local Notation runtime := (registered γ pool η).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation model := (ExtendedProgram.counted ExtendedScene.services).
  Local Notation missing := (reported (counted_error diagnose)).
  Local Notation args a k := (extended_input receiver a env (params k)).

  Definition entries : iProp Σ :=
    (fntbl_entry client (impl_client_checked_extended report probe api) ∗
      compact_extended runtime receiver owned model Failure.permitted api ∗
      occurred_spec runtime indicator probe ∗
      report_spec (indicator_entry report) runtime pointer_value missing ∗
      test_indicator runtime indicator)%I.

  Local Notation result k := (RegisteredResult.returned γ pool η (roots k)
    (outcome k) (final k)).
  Local Notation captured k :=
    (CaptureSweep.retained γ η pool (final k) (roots k) (outcome k)).

  Theorem wp_case a k :
    entries -∗ args a k -∗ runtime (initial k,roots k) None -∗
    WP call_extended client a {{ v,args a k ∗ tested tab (outcome k) v ∗ result k }}.
  Proof.
    iIntros "(Hfn & Hapi & Hprobe & Hreport & Hind) Ha Hw".
    iPoseProof (CheckedLedger.wp_case runtime receiver owned indicator client api probe report
      a k (roots k) with "[Hfn Hapi Hprobe Hreport Hind] Ha Hw") as "H".
    { iFrame. iApply owned_testable. }
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite /final_roots -(issued_same k) (tested_reply γ pool η tab)) in "H".
    iExact "H".
  Qed.

  (* The generated client leaves any exception pending. The caller
     can later transfer that root or keep a successful result. This
     continuation acts on exactly the graph from the API postcondition. *)
  Definition next k := (group_facts γ (records pool) ==∗ captured k)%I.

  Theorem wp_next a k :
    entries -∗ args a k -∗ runtime (initial k,roots k) None -∗
    WP call_extended client a {{ v,args a k ∗ tested tab (outcome k) v ∗ next k }}.
  Proof.
    iIntros "Hentry Ha Hw".
    iPoseProof (wp_case a k with "Hentry Ha Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ Hr]] Hfacts".
    by iApply (sweep_first γ η pool (final k) (roots k) (outcome k)
      with "Hfacts Hr").
  Qed.

  Theorem wp_duplicate a :
    entries -∗ args a Duplicate -∗ runtime (initial Duplicate,roots Duplicate) None -∗
    WP call_extended client a {{ v,args a Duplicate ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      (group_facts γ (records pool) ==∗
        group_facts γ (records (held Duplicate)) ∗ root γ arity_error ∗
        counted γ (held Duplicate) η (final Duplicate)
          (reply_roots (roots Duplicate) (outcome Duplicate)) None ∗
        retired_facts γ (candidates pool (reply_roots (roots Duplicate) (outcome Duplicate)))) }}.
  Proof.
    iIntros "Hentry Ha Hw". iPoseProof (wp_next a Duplicate with "Hentry Ha Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "[$ [[$ _] $]]".
  Qed.
End Graph.
