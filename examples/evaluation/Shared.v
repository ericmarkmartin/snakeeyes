From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram CacheProgram HookFetch
  EvalScene ExtendedScene ExtendedTrace CheckedTrace.
From SnakeEyes.Iris Require Import Ownership ArgumentList RootList LoanFrame CountedTransition
  RegisteredReply RegisteredResult RequiredResult ExtendedInputs ExtendedCoverage ExtendedShared.
Require SnakeEyes.Iris.ExtendedExample.
From SnakeEyes.CAPI Require Import Binding Exception OptionalObject Evaluation GraphStatus
  HandleTable HandleDrop HandleLoan CountedReply ExtendedLayout ExtendedCoverage CheckFrame.
From SnakeEyes.Examples.Evaluation Require Import Code.
Require SnakeEyes.Examples.Evaluation.Failure SnakeEyes.Examples.Evaluation.CheckedLedger.

Section Shared.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable indicator : world scene nat -> nat -> loc.
  Variable client api probe report : loc.
  Local Notation ordinary := (registered γ pool η).
  Local Notation state loans := (protected γ pool η loans).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation receive loans := (at_pointer tab (member loans)).
  Local Notation missing := (reported (counted_error diagnose)).
  Local Notation arg k := (ExtendedScene.input k).
  Local Notation held loans := (list_roots γ loans).

  Definition entries loans : iProp Σ :=
    (fntbl_entry client (impl_client_checked_extended report probe api) ∗
      realizes ExtendedScene.services pool γ η tab loans Failure.permitted api ∗
      checkable tab γ ordinary ∗ occurred_spec ordinary indicator probe ∗
      report_spec (indicator_entry report) ordinary pointer_value missing ∗
      test_indicator ordinary indicator)%I.

  Theorem wp_case a k loans rs :
    covers loans (slots (arg k)) ->
    entries loans -∗ words tab a (arg k) -∗ held loans -∗ ordinary (initial k,rs) None -∗
    WP call_extended client a {{ v,words tab a (arg k) ∗ held loans ∗
      tested tab (outcome k) v ∗ returned γ pool η rs (outcome k) (final k) }}.
  Proof.
    iIntros (Hcover) "(Hfn & Hapi & Htest & Hprobe & Hreport & Hind) Ha Hloans Hw".
    iPoseProof (ExtendedCoverage.api ExtendedScene.services pool γ η tab loans
      Failure.permitted api ExtendedExample.safe with "Htest Hapi") as "Hservice".
    iPoseProof (CheckedLedger.wp_case (state loans) (receive loans) owned indicator
      client api probe report a k rs with
      "[Hfn Hservice Hprobe Hreport Hind] [Ha] [Hloans Hw]") as "H".
    { iFrame "Hfn Hservice". iSplitL "Hprobe"; first by iApply CheckFrame.occurred.
      iSplitL "Hreport"; first by iApply CheckFrame.report.
      iSplit; [iApply owned_testable|by iApply CheckFrame.indicator]. }
    { rewrite (ExtendedCoverage.input tab loans a (arg k)). by iFrame. }
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "[Ha Hr]".
    iEval (rewrite (ExtendedCoverage.input tab loans a (arg k))) in "Ha".
    iDestruct "Ha" as "[$ _]".
    iEval (rewrite /protected CheckFrame.reply /final_roots -(issued_same k)
      (tested_reply γ pool η tab)) in "Hr". iExact "Hr".
  Qed.

  Theorem wp_shared a k :
    entries (shared k) -∗ words tab a (arg k) -∗ held (shared k) -∗
    ordinary (initial k,initial_roots k) None -∗
    WP call_extended client a {{ v,words tab a (arg k) ∗ held (shared k) ∗
      tested tab (outcome k) v ∗ returned γ pool η (initial_roots k) (outcome k) (final k) }}.
  Proof. exact (wp_case a k (shared k) (initial_roots k) (protects _)). Qed.

  (* There are five slots containing the same object. The caller
     starts with just one strong reference to it. *)
  Theorem wp_alias a :
    let k := Aliases in let rs := initial_roots k in
    entries (shared k) -∗ words tab a (arg k) -∗ held (shared k) -∗
    ordinary (initial k,rs) None -∗
    WP call_extended client a {{ v,words tab a (arg k) ∗ held (shared k) ∗
      tested tab (Returned value) v ∗ root γ value ∗
      ordinary (final k,rs ⊎ {[+ value +]}) None ∗
      ⌜multiplicity value rs = 1%nat ∧ multiplicity value (final_roots k rs) = 2%nat⌝ }}.
  Proof.
    iIntros (k rs) "Hsvc Ha Hloans Hw".
    iPoseProof (wp_shared a k with "Hsvc Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ [$ [$ $]]]]".
    iPureIntro. by destruct alias_counts as (Hone & Htwo & _).
  Qed.

  Theorem wp_duplicate a :
    let k := Duplicate in let rs := initial_roots k in
    entries (shared k) -∗ words tab a (arg k) -∗ held (shared k) -∗ ordinary (initial k,rs) None -∗
    WP call_extended client a {{ v,words tab a (arg k) ∗ held (shared k) ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ ordinary (final k,rs) (Some arity_error) ∗
      ⌜multiplicity value rs = 1%nat ∧ multiplicity left_key rs = 1%nat⌝ }}.
  Proof.
    iIntros (k rs) "Hsvc Ha Hloans Hw".
    iPoseProof (wp_shared a k with "Hsvc Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ [[$ _] [_ $]]]]".
    iPureIntro. exact (proj2 (proj2 (proj2 alias_counts))).
  Qed.
End Shared.
