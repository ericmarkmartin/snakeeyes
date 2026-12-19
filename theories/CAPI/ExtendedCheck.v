From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects ExtendedStages ExtendedProgram CheckedEvaluation
  EffectProgram CacheProgram HookFetch CheckedProgram.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList RegisteredReply RegisteredResult
  ExtendedProgram ExtendedInputs ExtendedCoverage OptionalObject RequiredResult.
Require SnakeEyes.Iris.RegisteredProbe.
From SnakeEyes.CAPI Require Import Binding Forward Reference ObjectCall Evaluation
  Exception OptionalObject OnAbsent RequiredResult CheckedEvaluation HandleTable HandleLoan
  GraphStatus HandleDrop CheckFrame CountedReply ExtendedFraction ExtendedStorage.

Section Arguments.
  Context `{!refinedcG Σ} {O : Type}.
  Variable receiver : loc -> O -> iProp Σ.

  Lemma typed q a x :
    input q receiver a x -∗
      ⌜Forall2 well_typed (extended_values a) parameters_ex⌝ ∗ input q receiver a x.
  Proof.
    iIntros "(%Hcounts & Harg)". iSplit; last by iFrame.
    destruct Hcounts as [Hargs [Hkws Hdefs]].
    iPureIntro. unfold parameters_ex,extended_values. check_arguments.
  Qed.
End Arguments.

Section Client.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id} {S A : Type}
    `{!ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Variable loans : list Id.
  Local Notation ordinary := (registered γ pool η).
  Local Notation state := (protected γ pool η loans).
  Local Notation model := (Runtime.ExtendedProgram.counted c).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation receiver := (at_pointer tab (member loans)).
  Local Notation caller q := (ExtendedFraction.input q receiver).
  Variable valid : CacheProgram.world S Id -> request Id -> Prop.
  Variable kind : CacheProgram.world S Id -> Id -> loc.

  Section General.
    Variable missing : CacheProgram.world S Id -> Id -> CacheProgram.world S Id -> Prop.

    Definition entries fn client api probe report : iProp Σ :=
      (fntbl_entry client fn ∗ links c pool γ η tab loans valid api ∗
        checkable tab γ ordinary ∗ occurred_spec ordinary kind probe ∗
        report_spec (indicator_entry report) ordinary pointer_value missing ∗
        test_indicator ordinary kind)%I.

    Theorem implement_observed q fn client api probe report :
      supported c pool -> on_absent parameters_ex "result" fn api probe report ->
      fntbl_entry client fn -∗ links c pool γ η tab loans valid api -∗
      checkable tab γ ordinary -∗ indicator_spec ordinary pointer_test (indicator_entry probe) -∗
      report_spec (indicator_entry report) ordinary pointer_value missing -∗
      checked_entry state owned (caller q) valid (ExtendedStages.evaluate model)
        missing extended_values client.
    Proof.
      iIntros (Hsafe Hshape) "Hfn Hapi Htest Hprobe Hreport".
      iApply (wp_observed state owned (caller q) valid (ExtendedStages.evaluate model)
        missing extended_values parameters_ex "result" fn api probe report client Hshape
        (typed receiver q) with "Hfn [Htest Hapi] [Hprobe] [Hreport] []").
      - by iApply (ExtendedStorage.api c pool γ η tab loans q valid api Hsafe with "Htest Hapi").
      - by iApply RegisteredProbe.reserve_branch.
      - by iApply CheckFrame.report.
      - iApply owned_testable.
    Qed.

    Theorem implement q fn client api probe report :
      supported c pool -> on_absent parameters_ex "result" fn api probe report ->
      entries fn client api probe report -∗
      checked_entry state owned (caller q) valid (ExtendedStages.evaluate model)
        missing extended_values client.
    Proof.
      iIntros (Hsafe Hshape) "(Hfn & Hapi & Htest & Hprobe & Hreport & Hind)".
      iApply (implement_observed q fn client api probe report Hsafe Hshape
        with "Hfn Hapi Htest [Hprobe Hind] Hreport").
      by iApply (test_occurred with "Hprobe Hind").
    Qed.

    Theorem wp_call q fn client api probe report a x w :
      supported c pool -> on_absent parameters_ex "result" fn api probe report ->
      valid w x -> entries fn client api probe report -∗ caller q a x -∗ state w None -∗
      WP call_extended client a {{ v,caller q a x ∗
        object_post state owned (staged missing model x w) v }}.
    Proof.
      iIntros (Hsafe Hshape Hv) "Hentry Ha Hw".
      iPoseProof (implement q fn client api probe report Hsafe Hshape with "Hentry") as "#H".
      rewrite object_resources_equiv. by iApply ("H" $! a x w with "[//] Ha Hw").
    Qed.
  End General.

  Variable diagnose : S -> Id * S.
  Local Notation reporter := (reported (counted_error diagnose)).

  (* The program calculates the service trace. Its deterministic
     conclusion is available only for the corresponding reporter. *)
  Theorem wp_verified q (client : loc) a x s rs out t :
    valid (s,rs) x -> covers loans (slots x) ->
    CheckedProgram.run c diagnose x s = (out,t) ->
    checked_entry state owned (caller q) valid (ExtendedStages.evaluate model)
      reporter extended_values client -∗ words tab q a x -∗
    list_roots γ loans -∗ ordinary (s,rs) None -∗
    WP call_extended client a {{ v,words tab q a x ∗ list_roots γ loans ∗
      tested tab out v ∗ returned γ pool η rs out t }}.
  Proof.
    iIntros (Hv Hcovers Hrun) "#Hverified Ha Hloans Hw".
    iAssert (WP call_extended client a {{ v,caller q a x ∗
      object_post state owned (staged reporter model x (s,rs)) v }})%I
      with "[Ha Hloans Hw]" as "H".
    { rewrite object_resources_equiv.
      iApply ("Hverified" $! a x (s,rs) with "[//] [Ha] [Hloans Hw]"); last by iFrame.
      rewrite (layout tab q (member loans) a x) coverage. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "[Ha Hr]".
    iEval (rewrite (layout tab q (member loans) a x)) in "Ha". iDestruct "Ha" as "[$ _]".
    iDestruct "Hr" as (r u Hr) "H".
    destruct (proj1 (CheckedProgram.exact c diagnose x s rs out t Hrun r u) Hr) as [-> ->].
    iEval (rewrite /protected CheckFrame.reply (tested_reply γ pool η tab)) in "H".
    iExact "H".
  Qed.

  Theorem wp_program q fn client api probe report a x s rs out t :
    supported c pool -> on_absent parameters_ex "result" fn api probe report ->
    valid (s,rs) x -> covers loans (slots x) ->
    CheckedProgram.run c diagnose x s = (out,t) ->
    entries reporter fn client api probe report -∗ words tab q a x -∗
    list_roots γ loans -∗ ordinary (s,rs) None -∗
    WP call_extended client a {{ v,words tab q a x ∗ list_roots γ loans ∗
      tested tab out v ∗ returned γ pool η rs out t }}.
  Proof.
    iIntros (Hsafe Hshape Hv Hcovers Hrun) "Hentry Ha Hloans Hw".
    iApply (wp_verified q client a x s rs out t Hv Hcovers Hrun
      with "[Hentry] Ha Hloans Hw").
    by iApply (implement reporter q fn client api probe report Hsafe Hshape).
  Qed.
End Client.
