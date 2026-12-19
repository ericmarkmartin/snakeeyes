From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import ReserveFields MakeTpCallTuple VectorFields
  VectorDispatchFrame SlotTpCallFrame SlotTpCallInvoke SlotTpCallModel PrependCopy
  BoundVectorLoan BoundEntry.
From SnakeEyes.Palladium Require Import PresenceGraph PresenceFailure PresenceCallName.
From SnakeEyes.Examples.CFunctions Require Import PresenceSlotName.

Local Open Scope nat_scope.

Module SlotBound.
  Import Watched FailedRead.
  Section Name.
    Context `{!refinedcG Σ}.
    Variable why : fault.
    Variable nested : world -> option nat -> iProp Σ.
    Variable receiver owned : loc -> nat -> iProp Σ.
    Variable target : loc -> method_target nat -> iProp Σ.
    Variable e : st_symbols.
    Variable share : Qp.
    Local Notation rt := (st_runtime e).
    Local Notation plan := (Target 39 None).

    (* The getter has already returned the callable. The name remains
       rooted throughout its execution, even though it is absent from
       the argument array. A zero count permits no item loads. *)
    Definition callback q :=
      (∀ m, receiver q 14 -∗ target m plan -∗
        mt_empty rt share -∗ nested initial None -∗
        ∃ fn info, vector_fields m (Some fn) info ∗
          (vector_fields m (Some fn) info -∗ ∀ u,
            ⌜val_to_Z u u64 = Some 0%Z⌝ -∗
            loc_in_bounds (pp_source (empty_tuple rt)) 0 -∗
            WP vector_public (fn_loc fn) m (pp_source (empty_tuple rt)) u NULL_loc {{ r,
              ⌜r = val_of_loc NULL_loc⌝ ∗ receiver q 14 ∗ target m plan ∗
              mt_empty rt share ∗ nested changed (Some (error why)) }}))%I.

    Lemma implement env mt dict vector size thread q :
      bc_code env mt dict vector (st_invoke e) size -∗
      pp_tuple (empty_tuple rt) 1 [] -∗ callback q -∗
      SlotName.chosen CallName.Bound why nested receiver owned target e thread share q.
    Proof.
      iIntros "Hcode Htuple Hcall" (m _) "Hq Htarget [_ Hcount] Hw".
      iDestruct ("Hcall" with "Hq Htarget Hcount Hw") as (fn info) "[Hfields Hbody]".
      iApply (wp_bound_call _ _ _ _ _ _ thread m (empty_tuple rt) fn info _
        with "Hcode Hfields").
      iIntros "Hfields". iExists 1%Qp, []. iFrame "Htuple".
      iIntros (u Hu) "(_ & _ & Hbase)".
      iApply (wp_wand with "(Hbody Hfields [] [Hbase])"); first done.
      { by iApply (heap_mapsto_loc_in_bounds_0 with "Hbase"). }
      iIntros (r) "(-> & Hq & Htarget & Hcount & Hw)".
      iFrame "Hq Htarget". iSplitL "Hcount"; first by iFrame.
      iSplit; first done. iExists (Raised (error why)),changed.
      iSplit; first done. iFrame "Hw". by iPureIntro; apply val_to_of_loc.
    Qed.
  End Name.
End SlotBound.
