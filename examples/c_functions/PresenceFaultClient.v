From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup OptionalStatus.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Presence PresenceCode ReleaseCode ReferenceWrappers
  ConstantCode ConstantCounts.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionOwnership ExpressionGraph
  PresenceGraph PresenceProgram PresenceRoots PresenceResume PresenceFailure PresenceFaultRoots
  PresenceFaultSafety.
From SnakeEyes.Examples.Lookup Require Import Code Proof.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients PresenceLiteral PresenceBound.

Module PresenceFault.
  Import Watched WatchCall FailedRead.
  Section Null.
    Context `{!refinedcG Σ}.

    Definition null_read (get p q : loc) status (P : iProp Σ) :=
      (∀ slot : loc, slot ↦|void*| -∗
        WP Call (Val get) [Val p; Val q; Val slot] {{ v,
          ⌜val_to_Z v i32 = Some status⌝ ∗ slot ↦ val_of_loc NULL_loc ∗ P }})%I.

    (* A null output never needs a header or a deallocation callback.
       The status distinguishes the miss from the propagated error. *)
    Theorem client_null kind client api get xdec dec p q status (P : iProp Σ) :
      fntbl_entry client (presence_client kind Propagate api) -∗
      fntbl_entry api (checked_body kind get xdec) -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      null_read get p q status P -∗
      WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some status⌝ ∗ P }}.
    Proof.
      iIntros "Hclient Hapi Hx Hget".
      have Hfn : presence_client kind Propagate api = binary_forwarder api by destruct kind.
      rewrite Hfn. iApply (wp_forward_pair with "Hclient").
      iApply (wp_presence_path with "Hapi"). iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hget Hslot)"). iIntros (v) "(%Hv & Hs & HP)".
      iExists NULL_loc,status. iFrame "Hs". iSplit; first done.
      iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc NULL_loc) with "Hx []").
      { iApply wp_if_precond_null. }
      rewrite decide_True; last done. by iFrame.
    Qed.
  End Null.

  Local Open Scope nat_scope.
  Section Client.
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

    Definition required box lookup table filename bad : iProp Σ :=
      match why with
      | MissingField =>
          fntbl_entry box (impl_client_constant lookup) ∗
          fntbl_entry lookup (impl_Py_GetConstant table filename bad) ∗
          initialized_table constants ptr table
      | OtherFailure => emp
      end%I.

    Definition returned table : iProp Σ :=
      match why with
      | MissingField => initialized_table constants ptr table
      | OtherFailure => emp
      end.

    (* The nonmatching error path needs no entry for either constant
       function. It transfers the exact exception in the changed world
       without invoking visit or first. *)
    Theorem evaluate check api get xdec dec box lookup table filename bad :
      fntbl_entry check (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      (physical initial None -∗ null_read get (ptr 2) (ptr 6) (optional_status (raw why))
        (physical mid (pending (raw why)))) -∗
      required box lookup table filename bad -∗
      frame caller initial None -∗ physical initial None -∗
      run (CPresence.entry constants check box) (ptr 2, ptr 6) (λ out,
        ⌜out = answer ∧ frame_execution body (FailedRead.api why)
          (args CheckPresence true) initial out (final why)⌝ ∗
        frame (FaultRoots.exported why ++ caller) (final why) (pending answer) ∗
        physical mid (pending answer) ∗ returned table).
    Proof.
      rewrite /required /returned.
      iIntros "Hcheck Hapi Hx Hget Hservices Hinputs Hphys".
      iApply fupd_wp.
      iMod (FaultSafety.prepare γ why with "Hinputs") as "[Hframe %Hready]".
      iModIntro. iApply wp_fupd.
      iPoseProof (client_null Attribute check api get xdec dec _ _ _ _
        with "Hcheck Hapi Hx (Hget Hphys)") as "Hread".
      iApply (wp_wand with "Hread"). iIntros (v) "[%Hv Hphys]".
      iMod (FaultRoots.optional γ why with "Hframe") as "Hframe".
      destruct why.
      - iModIntro. iExists (Returned false). iSplit; first done. iApply wp_fupd.
        iDestruct "Hservices" as "(Hbox & Hlookup & Htable)".
        iPoseProof (PresenceLiteral.read constants heap ptr table γ policy
          box lookup filename bad false FaultRoots.held mid PresenceBound.constants_live
          with "Hbox Hlookup Htable Hframe") as "Hread".
        iApply (wp_wand with "Hread"). iIntros (u) "(_ & Htable & Hframe)".
        iMod (FaultSafety.finish γ MissingField Hready with "Hframe") as "[Hfinal %Hrun]".
        iModIntro. iFrame "Hfinal Hphys Htable". done.
      - iMod (FaultSafety.finish γ OtherFailure Hready with "Hframe") as "[Hfinal %Hrun]".
        iModIntro. iExists (Raised 7). iSplit; first done.
        iFrame "Hfinal Hphys". by iSplit.
    Qed.
  End Client.
End PresenceFault.
