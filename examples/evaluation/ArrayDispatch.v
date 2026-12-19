From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram CacheProgram HookFetch
  EvalScene ExtendedScene ExtendedTrace CheckedTrace.
From SnakeEyes.Iris Require Import Contract Ownership RegisteredReply RegisteredResult
  ExtendedProgram ExtendedExample CheckedExample RequiredResult.
From SnakeEyes.CAPI Require Import Binding Reference Exception OptionalObject Evaluation
  HandleTable HandleLoan ExtendedExport ExtendedTable CountedReply.
From SnakeEyes.Examples.Evaluation Require Import Code.
Require SnakeEyes.Examples.Evaluation.Failure SnakeEyes.Examples.Evaluation.CheckedGraph.

Section Export.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation c := ExtendedScene.services.
  Local Notation runtime := (registered γ pool η).
  Local Notation receiver := (at_pointer tab (root γ)).
  Local Notation input a k := (extended_input receiver a env (params k)).
  Local Notation handler := (ExtendedProgram.entry c pool γ η).
  Local Notation adapter := (ExtendedTable.entry c pool γ η tab).

  (* This service runs without a link assumption. Its input variables
     are Caesium values. The three arrays are read with pointer loads. *)
  Theorem run_adapter a k rs :
    input a k -∗ runtime (initial k,rs) None -∗
    Contract.run adapter a (λ v,input a k ∗ optional_ref receiver (encode_result id None (result k)).1 v ∗
      runtime (final k,final_roots k rs) (error k))%I.
  Proof.
    iIntros "Ha Hw".
    iPoseProof (ExtendedExport.run_entry runtime receiver receiver
      (Runtime.ExtendedProgram.counted c) Failure.permitted
      (read_pointer tab) (HandleLoan.optional tab) handler (publish_pointer tab)
      a (ExtendedScene.input k) (initial k,rs) (Failure.allowed k rs)
      with "[] Ha Hw") as "H".
    { iApply (ExtendedTable.implement c pool γ η tab _ safe). }
    iApply (run_wand adapter with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r t Hstep) "Hr".
    by destruct (proj1 (ExtendedTrace.exact k rs r t) Hstep) as [-> ->].
  Qed.

  Variable indicator : world scene nat -> nat -> loc.
  Variable client api probe report : loc.
  Local Notation missing := (reported (counted_error diagnose)).

  (* The actual C ABI still requires a WP for the entry and the two
     exception services, plus permission to test any non-null pointer. *)
  Definition entries : iProp Σ :=
    (fntbl_entry client (impl_client_checked_extended report probe api) ∗
      links runtime receiver Failure.permitted (read_pointer tab) (HandleLoan.optional tab)
        handler (publish_pointer tab) api ∗
      checkable tab γ runtime ∗ occurred_spec runtime indicator probe ∗
      report_spec (indicator_entry report) runtime pointer_value missing ∗
      test_indicator runtime indicator)%I.

  Theorem wp_checked a k :
    entries -∗ input a k -∗ runtime (initial k,roots k) None -∗
    WP call_extended client a {{ v,input a k ∗ tested tab (outcome k) v ∗
      RegisteredResult.returned γ pool η (roots k) (outcome k) (final k) }}.
  Proof.
    iIntros "(Hfn & Hapi & Htest & Hprobe & Hreport & Hind) Ha Hw".
    iPoseProof (counted_api c pool γ η tab Failure.permitted api safe with "Htest Hapi")
      as "Hservice".
    iApply (CheckedGraph.wp_case γ η tab receiver indicator client api probe report
      a k with "[-Ha Hw] Ha Hw"). by iFrame.
  Qed.
End Export.
