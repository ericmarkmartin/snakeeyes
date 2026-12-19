From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CPython Require Import PresenceCode ReleaseCode ConstantCode ConstantCounts Immortal
  OptionalAttrFrame OptionalAttrRoute OptionalAttr OptionalAttrIndicator.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionOwnership ExpressionGraph
  PresenceGraph PresenceProgram PresenceRoots PresenceResume PresenceFailure PresenceFaultRoots.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients PresenceLast
  PresenceRootCount PresenceContinuation PresenceFaultClient PresenceDictionary PresenceIndicator.

(* Substitute the generated optional lookup for the previous service
   assumption. Only the internal dictionary/descriptor call, possibly
   a finalizer, and the remaining abstract expressions stay open. *)
Module PresenceWalk.
  Import Watched WatchCall.
  Local Open Scope nat_scope.
  Section Called.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable e : attr_symbols.
    Local Notation frame :=
      (protected_frame γ heap (tracing_policy heap reserve retirement γ)).
    Local Notation header t := (attr_header (ptr 2) (ptr 6) t (oa_generic e)).
    Local Notation walk := (attr_dict e (ptr 2) (ptr 6)).
    Local Notation mid := (Snapshot Detached []).

    Section Found.
      Variable pinned : bool.
      Variable physical : world -> iProp Σ.
      Local Notation inputs := (PresenceResume.caller pinned).
      Local Notation next := (PresenceRootCount.next pinned).
      Local Notation final := (finish CheckPresence pinned).

      Theorem found check api get xdec dec dealloc test box lookup table filename bad :
        ptr 14 ≠ NULL_loc ->
        fntbl_entry check (impl_client_has_attr_checked api) -∗
        fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
        fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
        PresenceLast.entries xdec dec dealloc test -∗
        (physical initial -∗ ∃ t, header t ∗
          (header t -∗ WP walk {{ v, ⌜v = val_of_loc (ptr 14)⌝ ∗
            full_count (ptr 14) (PresenceRootCount.count pinned) 1 ∗ physical mid }})) -∗
        PresenceRootCount.cleanup ptr pinned physical dealloc -∗
        fntbl_entry box (impl_client_constant lookup) -∗
        fntbl_entry lookup (impl_Py_GetConstant table filename bad) -∗
        initialized_table constants ptr table -∗
        frame inputs initial None -∗ physical initial -∗
        run (CPresence.entry constants check box) (ptr 2, ptr 6) (λ out,
          ⌜out = Returned 26 ∧
            frame_execution body (WatchCall.api pinned) (args CheckPresence pinned)
              initial out final ∧ visited final = [if pinned then 13 else 11]⌝ ∗
          frame (26 :: inputs) final None ∗ initialized_table constants ptr table ∗
          physical next ∗ PresenceRootCount.remainder ptr pinned).
      Proof.
        iIntros (Hnz) "Hclient Hapi Hget Hchecks Hentries Hwalk Hcleanup Hbox Hread Htable Hroots Hphys".
        iApply (PresenceContinuation.evaluate γ ptr pinned physical check api get xdec
          dec dealloc test box lookup table filename bad Hnz with
          "Hclient Hapi Hentries [Hget Hchecks Hwalk] Hcleanup Hbox Hread Htable Hroots Hphys").
        iIntros "Hphys". iDestruct ("Hwalk" with "Hphys") as (t) "[Hheader Hwalk]".
        by iApply (PresenceDictionary.found e get _ _ t _ _ _ Hnz
          with "Hget Hchecks Hheader Hwalk").
      Qed.
    End Found.

    Section Failure.
      Variable why : FailedRead.fault.
      Variable kind : world -> nat -> loc.
      Variable tls thread : loc.
      Variable rest : world -> option nat -> iProp Σ.
      Local Notation state := (PresenceIndicator.state ptr kind tls thread rest).
      Local Notation inputs := (PresenceResume.caller true).
      Local Notation raw := (FailedRead.raw why).
      Local Notation answer := (FailedRead.result why).
      Local Notation final := (FailedRead.final why).

      Theorem failed check api get xdec dec current thread_get box lookup table filename bad :
        fntbl_entry check (impl_client_has_attr_checked api) -∗
        fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
        fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
        fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
        PresenceIndicator.entries tls e current thread_get -∗
        (state initial None -∗ ∃ t, header t ∗
          (header t -∗ WP walk {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ state mid (pending raw) }})) -∗
        PresenceFault.required ptr why box lookup table filename bad -∗
        frame inputs initial None -∗ state initial None -∗
        run (CPresence.entry constants check box) (ptr 2, ptr 6) (λ out,
          ⌜out = answer ∧ frame_execution body (FailedRead.api why)
            (args CheckPresence true) initial out final⌝ ∗
          frame (FaultRoots.exported why ++ inputs) final (pending answer) ∗
          state mid (pending answer) ∗ PresenceFault.returned ptr why table).
      Proof.
        iIntros "Hclient Hapi Hget Hchecks Hx Hentries Hwalk Hbox Hroots Hphys".
        iApply (PresenceFault.evaluate γ ptr why state check api get xdec dec
          box lookup table filename bad with
          "Hclient Hapi Hx [Hget Hchecks Hentries Hwalk] Hbox Hroots Hphys").
        iIntros "Hphys". iDestruct ("Hwalk" with "Hphys") as (t) "[Hheader Hwalk]".
        have Hcode : optional_status raw = attr_null_code (pending raw) by destruct why.
        rewrite Hcode.
        iPoseProof (PresenceIndicator.probe ptr kind tls thread rest e
          current thread_get with "Hentries") as "Hprobe".
        by iApply (PresenceDictionary.empty e get _ _ t state mid (pending raw)
          with "Hget Hchecks Hprobe Hheader Hwalk").
      Qed.
    End Failure.
  End Called.
End PresenceWalk.
