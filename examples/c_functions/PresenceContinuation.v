From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CPython Require Import PresenceCode ConstantCode ConstantCounts.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionOwnership ExpressionGraph
  PresenceGraph PresenceProgram PresenceRoots PresenceResume.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients PresenceLast
  PresenceRootCount PresenceLiteral PresenceBound.

(* A Caesium implementation of the selected instruction sits between
   two Palladium trace fragments. The physical resource is returned
   at the service boundary. The later visit and first calls run under
   the abstract expression model. *)
Module PresenceContinuation.
  Import Watched WatchCall.
  Local Open Scope nat_scope.
  Section Client.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable pinned : bool.
    Variable physical : world -> iProp Σ.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation inputs := (PresenceResume.caller pinned).
    Local Notation next := (PresenceRootCount.next pinned).
    Local Notation final := (finish CheckPresence pinned).
    Local Notation held := (PresenceRootCount.held pinned).

    Theorem evaluate check api get xdec dec dealloc test
        box lookup constants_array filename bad :
      ptr 14 ≠ NULL_loc ->
      fntbl_entry check (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      PresenceLast.entries xdec dec dealloc test -∗
      (physical initial -∗ PresenceLast.hit get (ptr 2) (ptr 6)
        (ptr 14) (PresenceRootCount.count pinned) (physical (Snapshot Detached []))) -∗
      PresenceRootCount.cleanup ptr pinned physical dealloc -∗
      fntbl_entry box (impl_client_constant lookup) -∗
      fntbl_entry lookup (impl_Py_GetConstant constants_array filename bad) -∗
      initialized_table constants ptr constants_array -∗
      frame inputs initial None -∗ physical initial -∗
      run (CPresence.entry constants check box) (ptr 2, ptr 6) (λ out,
        ⌜out = Returned 26 ∧
          frame_execution body (WatchCall.api pinned) (args CheckPresence pinned)
            initial out final ∧
          visited final = [if pinned then 13 else 11]⌝ ∗
        frame (26 :: inputs) final None ∗
        initialized_table constants ptr constants_array ∗ physical next ∗
        PresenceRootCount.remainder ptr pinned).
    Proof.
      iIntros (Hnz) "Hcheck Hapi Hdec Hget Hfree Hbox Hlookup Htable Hinputs Hphys".
      iApply fupd_wp.
      iMod (PresenceResume.prepare γ pinned with "Hinputs") as "[Hframe %Hready]".
      iModIntro.
      iPoseProof (PresenceRootCount.checked γ ptr pinned physical check api get xdec
        dec dealloc test Hnz with "Hcheck Hapi Hdec Hget Hfree Hframe Hphys") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hframe & Hphys & Hcount)".
      destruct Hv as [Hv _].
      iExists (Returned true). iSplit; first done.
      iApply wp_fupd.
      iPoseProof (PresenceLiteral.read constants heap ptr constants_array γ policy
        box lookup filename bad true held next PresenceBound.constants_live
        with "Hbox Hlookup Htable Hframe") as "Hread".
      iApply (wp_wand with "Hread"). iIntros (u) "(_ & Htable & Hframe)".
      iMod (PresenceResume.continue γ pinned Hready with "Hframe") as "[Hfinal %Hrun]".
      iModIntro. iFrame "Hfinal Htable Hphys Hcount". iPureIntro.
      split; first done. split; first done. by destruct pinned.
    Qed.
  End Client.
End PresenceContinuation.
