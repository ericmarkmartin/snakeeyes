From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import PresenceCode ReleaseCode Thread VectorFields
  VectorDispatch OptionalAttrFrame OptionalAttrRoute OptionalAttrCustom
  OptionalAttrExceptions OptionalAttrNoArgs.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionOwnership ExpressionGraph
  PresenceGraph PresenceRoots PresenceResume PresenceFailure PresenceFaultRoots
  PresenceReroute PresenceRerouteSafety.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import Code PresenceClients PresenceLiteral
  PresenceBound PresenceFaultClient PresenceRelay PresenceName.

Local Open Scope nat_scope.

Module RerouteClient.
  Import Watched FailedRead NameSlot.
  Section Check.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable why : fault.
    Variable physical : world -> option nat -> iProp Σ.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation caller := (PresenceResume.caller true).
    Local Notation mid := (FailedRead.changed).
    Local Notation answer := (FailedRead.result why).
    Local Notation slot := (NameSlot.model why).

    (* The C service returns at mid. The graph execution then continues
       with the expression's remaining operands, or skips all of them
       on an unmatched exception. No physical visit or first is assumed. *)
    Definition completed table out :=
      (⌜out = answer ∧ frame_execution body (NameSlot.api why) arguments initial out (final why)⌝ ∗
        frame (FaultRoots.exported why ++ caller) (final why) (pending answer) ∗
        physical mid (pending answer) ∗ PresenceFault.returned ptr why table)%I.

    Lemma resume check box lookup table filename bad :
      WP call_pair check (ptr 2) (ptr 14) {{ v,
        ⌜val_to_Z v i32 = Some (PresenceRelay.status slot (error why))⌝ ∗
        PresenceRelay.after slot physical (error why) mid }} -∗
      PresenceFault.required ptr why box lookup table filename bad -∗
      frame caller initial None -∗
      run (CPresence.entry constants check box) (ptr 2,ptr 14) (completed table).
    Proof.
      iIntros "Hread Hservices Hinputs".
      iApply fupd_wp.
      iMod (NameSafety.prepare γ why with "Hinputs") as "[Hframe %Hready]".
      iModIntro. iApply wp_fupd.
      iApply (wp_wand with "Hread"). iIntros (v) "[%Hv Hphys]".
      iMod (FaultRoots.optional_at γ NameSafety.held why with "Hframe") as "Hframe".
      rewrite /completed /PresenceFault.required /PresenceFault.returned.
      destruct why.
      - iDestruct "Hphys" as (w) "[%Hclear Hphys]".
        change (w = mid) in Hclear. subst w.
        iModIntro. iExists (Returned false). iSplit; first done. iApply wp_fupd.
        iDestruct "Hservices" as "(Hbox & Hlookup & Htable)".
        iPoseProof (PresenceLiteral.read constants heap ptr table γ policy
          box lookup filename bad false NameSafety.held mid PresenceBound.constants_live
          with "Hbox Hlookup Htable Hframe") as "Hbox".
        iApply (wp_wand with "Hbox"). iIntros (u) "(_ & Htable & Hframe)".
        iMod (NameSafety.finish γ MissingField Hready with "Hframe") as "[Hfinal %Hrun]".
        iModIntro. iFrame "Hfinal Hphys Htable". done.
      - iMod (NameSafety.finish γ OtherFailure Hready with "Hframe") as "[Hfinal %Hrun]".
        iModIntro. iExists (Raised 7). iSplit; first done.
        iFrame "Hfinal Hphys". by iSplit.
    Qed.

    Variable view : exception_view world nat nat.
    Variable kind : world -> nat -> loc.
    Variable borrow own owned : loc -> nat -> iProp Σ.
    Variable other : nat -> nat -> world -> world -> Prop.
    Variable e : attr_symbols.
    Variable lib : attr_helpers.
    Variable thread : loc.
    Variable vector : vector_symbols.

    (* The callable name and the literal have the same text. The
       translated Relay uses the local name at pointer 14, while the
       later LookupAttribute instruction reads name 6 from the pool. *)
    Theorem evaluate check api get xdec dec target entry t cls flags box lookup table filename bad :
      attr_custom e target ->
      fntbl_entry check (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      fntbl_entry (fn_loc target) (impl_client_relay entry) -∗
      attr_helper_entries e lib -∗ attr_helper_access slot view physical kind borrow own other e lib thread -∗
      noargs_entry vector entry -∗ thread_get physical (vc_get vector) thread -∗
      vd_entries physical owned vector thread -∗
      PresenceName.header (ptr 2) (ptr 14) t target cls flags -∗
      (PresenceName.header (ptr 2) (ptr 14) t target cls flags -∗
        PresenceName.fallback physical thread vector (ptr 14) initial (error why) mid) -∗
      PresenceFault.required ptr why box lookup table filename bad -∗
      frame caller initial None -∗ physical initial None -∗
      run (CPresence.entry constants check box) (ptr 2,ptr 14) (completed table).
    Proof.
      iIntros (Hcustom) "Hclient Hapi Hx Hget Hcheck Hrelay Hentries Haccess
        Hfn Hthread Hdispatch Hheader Hcall Hservices Hinputs Hw".
      iApply (resume check box lookup table filename bad with "[-Hservices Hinputs] Hservices Hinputs").
      by iApply (PresenceName.exceptional slot view physical kind borrow own other e lib
        thread vector owned check api get xdec dec target entry t (ptr 2) (ptr 14)
        cls flags initial (error why) mid Hcustom with
        "Hclient Hapi Hx Hget Hcheck Hrelay Hentries Haccess Hfn Hthread Hdispatch Hheader Hw Hcall").
    Qed.
  End Check.
End RerouteClient.
