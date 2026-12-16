From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Binary Indexed Forward Reference StringMutation.
From SnakeEyes.CPython Require Import UnicodeJoinFrame UnicodeAppendGuard UnicodeAppendReport
  UnicodeAppendArguments UnicodeAppendDiagnostic UnicodeAppendDrop UnicodeAppendMissing
  ReleaseCode Release AppendDelBody.
From SnakeEyes.Examples.StringMutation Require Import Code.

Section Null.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  (* A NULL address for the slot itself is a different diagnostic
     site. It does not require a strong_slot or access to q. *)
  Theorem wp_client_append_no_slot client api e d current typ q w err :
    fntbl_entry client (impl_client_append api) -∗ fntbl_entry api (ua_body e) -∗
    ua_diagnostic runtime exception_type e MissingSlot d current typ (fail model BadAppend) err -∗
    runtime w err -∗
    WP call_pair client NULL_loc q {{ _, ∃ next mid,
      ⌜ua_exception (fail model BadAppend) err w next mid⌝ ∗ runtime mid (Some next) }}.
  Proof.
    iIntros "Hclient Hfn Hdiag Hw".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc NULL_loc; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_ua_null with "Hfn").
    iApply (ua_report_from_thread with "Hdiag Hw"). iIntros (next mid Hstep) "Hw".
    iExists next, mid. by iFrame.
  Qed.

  Theorem wp_client_append_missing client api e d current typ pv q left right w err :
    left = None ∨ right = None ->
    fntbl_entry client (impl_client_append api) -∗ fntbl_entry api (ua_body e) -∗
    ua_testable q -∗
    ua_diagnostic runtime exception_type e BadOperands d current typ (fail model BadAppend) err -∗
    ua_release model runtime owned e -∗
    strong_slot owned pv left -∗ live_argument receiver q right -∗ runtime w err -∗
    WP call_pair client pv q {{ _, live_argument receiver q right ∗
      ∃ next after, ⌜append model (max_int ssize_t) Unicode Keep left right w err None (Some next) after⌝ ∗
      strong_slot owned pv None ∗ runtime after (Some next) }}.
  Proof.
    iIntros (Hcase) "Hclient Hfn Htest Hdiag Hrelease Hp Hq Hw".
    iAssert (⌜left = None ∨ q = NULL_loc⌝)%I as %Hmissing.
    { destruct Hcase as [-> | ->]; first by auto. iDestruct "Hq" as %->. by auto. }
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iPoseProof (wp_ua_missing model runtime owned exception_type api e d current typ pv q left w err
      Hmissing with "Hfn Htest Hdiag Hrelease Hp Hw") as "Hdo".
    iApply (wp_wand with "Hdo"). iIntros (v) "(%next & %after & %Hclear & Hp & Hw)".
    iFrame "Hq". iExists next, after. iFrame. iPureIntro. exists after.
    destruct left, right; simpl in *; naive_solver.
  Qed.

  (* Consume still releases the nullable right operand after the
     failure and after any finalizer of the old left operand. *)
  Theorem wp_client_append_del_missing client wrapper api xdec e d current typ pv q left right w err :
    left = None ∨ right = None ->
    fntbl_entry client (impl_client_append_del wrapper) -∗
    fntbl_entry wrapper (append_del_body Unicode api xdec) -∗
    fntbl_entry api (ua_body e) -∗ fntbl_entry xdec (impl_Py_XDECREF (ua_dec e)) -∗ ua_testable q -∗
    ua_diagnostic runtime exception_type e BadOperands d current typ (fail model BadAppend) err -∗
    ua_release model runtime owned e -∗
    strong_slot owned pv left -∗ optional_ref owned right (val_of_loc q) -∗ runtime w err -∗
    WP call_pair client pv q {{ _, ∃ next after,
      ⌜append model (max_int ssize_t) Unicode Consume left right w err None (Some next) after⌝ ∗
      strong_slot owned pv None ∗ runtime after (Some next) }}.
  Proof.
    iIntros (Hcase) "Hclient Hwrapper Hfn Hxdec Htest Hdiag
      (%dealloc & %check & #Hdec & #Hbit & #Hcounts) Hp Hq Hw".
    iAssert (⌜left = None ∨ q = NULL_loc⌝)%I as %Hmissing.
    { destruct Hcase as [-> | ->]; first by auto. iDestruct "Hq" as %Hv.
      rewrite val_to_of_loc in Hv. injection Hv as ->. by auto. }
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client wrapper
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_append_del_body with "Hwrapper").
    iPoseProof (wp_ua_missing model runtime owned exception_type api e d current typ pv q left w err
      Hmissing with "Hfn Htest Hdiag [] Hp Hw") as "Hdo".
    { iExists dealloc, check. by iFrame "#". }
    iApply (wp_wand with "Hdo"). iIntros (v) "(%next & %mid & %Hclear & Hp & Hw)".
    iPoseProof (wp_Py_XDECREF with "Hxdec Hdec Hbit Hcounts") as "#Hrun".
    iApply (wp_wand with "(Hrun Hq Hw)"). iIntros (r) "(%after & %Hright & Hw)".
    iExists next, after. iFrame. iPureIntro. exists mid.
    destruct left, right; simpl in *; naive_solver.
  Qed.
End Null.
