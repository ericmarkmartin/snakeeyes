From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExtendedStages ExtendedProgram
  CheckedProgram EffectProgram HookFetch.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList RegisteredReply
  RegisteredResult RegisteredRequired ExtendedProgram ExtendedInputs ExtendedCoverage.
From SnakeEyes.CAPI Require Import Evaluation HandleTable HandleDrop HandleLoan
  CountedReply OnAbsent RequiredResult CheckedEvaluation ExtendedStorage ExtendedFraction
  RegisteredProbe ExtendedCheck.

Section Reporter.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id} {S A : Type}
    `{!ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Variable loans : list Id.
  Variable valid : world S Id -> request Id -> Prop.
  Variable diagnose : S -> Id * S.
  Local Notation ordinary := (registered γ pool η).
  Local Notation state := (protected γ pool η loans).
  Local Notation receiver := (at_pointer tab (member loans)).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation model := (Runtime.ExtendedProgram.counted c).
  Local Notation missing := (reported (counted_error diagnose)).

  (* Each link is to a particular binding, including the indicator
     read and the reporting update. The C side supplies permission for
     the tests it performs. No extra class test is assumed of the state. *)
  Definition entries fn client api probe report : iProp Σ :=
    (fntbl_entry client fn ∗ links c pool γ η tab loans valid api ∗
      checkable tab γ ordinary ∗ RegisteredProbe.probe (S:=S) γ η tab probe ∗
      RegisteredProbe.report γ pool η tab diagnose report)%I.

  Theorem implement q fn client api probe report :
    supported c pool -> RegisteredRequired.ready pool diagnose ->
    on_absent parameters_ex "result" fn api probe report ->
    entries fn client api probe report -∗
    checked_entry state owned (input q receiver) valid (evaluate model)
      missing extended_values client.
  Proof.
    iIntros (Hsafe Hlive Hshape) "(Hfn & Hbody & Htest & Hprobe & Hreport)".
    iApply (implement_observed c pool γ η tab loans valid missing q fn client api probe
      report Hsafe Hshape with "Hfn Hbody Htest [Hprobe] [Hreport]").
    - by iApply (RegisteredProbe.branch γ pool η tab with "Hprobe").
    - by iApply (RegisteredProbe.reporter γ pool η tab diagnose with "Hreport").
  Qed.

  Theorem wp_program q fn client api probe report a x s rs out t :
    supported c pool -> RegisteredRequired.ready pool diagnose ->
    on_absent parameters_ex "result" fn api probe report ->
    valid (s,rs) x -> covers loans (slots x) ->
    CheckedProgram.run c diagnose x s = (out,t) ->
    entries fn client api probe report -∗ words tab q a x -∗
    list_roots γ loans -∗ ordinary (s,rs) None -∗
    WP call_extended client a {{ v,words tab q a x ∗ list_roots γ loans ∗
      tested tab out v ∗ returned γ pool η rs out t }}.
  Proof.
    iIntros (Hsafe Hlive Hshape Hv Hcover Hrun) "Hentry Ha Hloans Hw".
    iApply (wp_verified c pool γ η tab loans valid diagnose q client a x s rs out t
      Hv Hcover Hrun with "[Hentry] Ha Hloans Hw").
    by iApply (implement q fn client api probe report Hsafe Hlive Hshape).
  Qed.
End Reporter.
