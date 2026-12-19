From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Evaluation
  CacheProgram HookFetch EvalScene ExtendedScene ExtendedTrace ExtendedProgram
  CheckedProgram CheckedTrace.
From SnakeEyes.Iris Require Import Ownership CountedGraph CountedTransition
  RegisteredReply RequiredResult CheckedExample.
From SnakeEyes.CAPI Require Import Binding Reference Exception OptionalObject
  Evaluation ExtendedBinding CheckedEvaluation.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.
Require SnakeEyes.Examples.Evaluation.Failure.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable indicator : world scene nat -> nat -> loc.
  Variable client api probe report : loc.
  Local Notation q := (ExtendedProgram.counted ExtendedScene.services).
  Local Notation missing := (reported (counted_error diagnose)).
  Local Notation args a k := (extended_input receiver a env (params k)).

  (* The reporter service is specialized to this interpreter's
     preallocated error. The ordinary version in Checked.v admits all
     outcomes of the public PyErr_NoMemory contract. *)
  Definition entries : iProp Σ :=
    (fntbl_entry client (impl_client_checked_extended report probe api) ∗
      compact_extended runtime receiver owned q Failure.permitted api ∗
      occurred_spec runtime indicator probe ∗
      report_spec (indicator_entry report) runtime pointer_value missing ∗
      test_objects owned ∗ test_indicator runtime indicator)%I.

  Theorem wp_case a k rs :
    entries -∗ args a k -∗ runtime (initial k,rs) None -∗
    WP call_extended client a {{ v,args a k ∗
      new_ref_result runtime owned (outcome k) (final k,final_roots k rs) v }}.
  Proof.
    iIntros "(Hfn & Hapi & Hprobe & Hreport & Htest & Hind) Ha Hw".
    iPoseProof (CheckedEvaluation.wp_dispatch runtime receiver owned indicator missing q
      Failure.permitted _ client api probe report (checked_shape api probe report)
      with "Hfn Hapi Hprobe Hreport Htest Hind") as "Hclient".
    iPoseProof (CheckedEvaluation.wp_selected runtime receiver owned missing q
      Failure.permitted client a env (params k) (initial k,rs)
      (Failure.allowed k rs) with "Hclient Ha Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r u Hr) "H".
    by destruct (proj1 (CheckedTrace.exact k rs r u) Hr) as [-> ->].
  Qed.

  Theorem wp_allocation a rs :
    entries -∗ args a NoStorage -∗ runtime (initial NoStorage,rs) None -∗
    WP call_extended client a {{ v,args a NoStorage ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final NoStorage,rs) (Some memory_error) }}.
  Proof. exact (wp_case a NoStorage rs). Qed.

  Theorem wp_duplicate a rs :
    entries -∗ args a Duplicate -∗ runtime (initial Duplicate,rs) None -∗
    WP call_extended client a {{ v,args a Duplicate ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final Duplicate,rs) (Some arity_error) }}.
  Proof. exact (wp_case a Duplicate rs). Qed.

  Theorem wp_alias a rs :
    entries -∗ args a Aliases -∗ runtime (initial Aliases,rs) None -∗
    WP call_extended client a {{ v,args a Aliases ∗ optional_ref owned (Some value) v ∗
      runtime (final Aliases,rs ⊎ {[+ value +]}) None }}.
  Proof. exact (wp_case a Aliases rs). Qed.
End Clients.

Section Counted.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable indicator : world scene nat -> nat -> loc.
  Variable client api probe report : loc.
  Local Notation runtime := (registered γ pool η).
  Local Notation calls := (entries runtime receiver owned indicator client api probe report).
  Local Notation args a := (extended_input receiver a env (params NoStorage)).
  Local Notation rs := (roots NoStorage).
  Local Notation all := (with_indicator rs (Some memory_error)).

  (* Instantiate the caller's runtime resource itself with the counted
     object store. The client gets back all argument permissions and one
     distinct occurrence in the indicator. *)
  Theorem wp_failed_graph a :
    calls -∗ args a -∗ runtime (initial NoStorage,rs) None -∗
    WP call_extended client a {{ v,args a ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      object_store γ pool all ∗ ghost_var η 1 (final NoStorage,Some memory_error) ∗
      root γ memory_error ∗
      ⌜multiplicity memory_error rs = 0%nat ∧ multiplicity memory_error all = 1%nat ∧
        multiplicity value rs = 5%nat⌝ }}.
  Proof.
    iIntros "Hentry Ha Hw".
    iPoseProof (wp_allocation runtime receiver owned indicator client api probe report
      a rs with "Hentry Ha Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ [$ [$ $]]]]".
    iPureIntro. exact allocation_counts.
  Qed.
End Counted.
