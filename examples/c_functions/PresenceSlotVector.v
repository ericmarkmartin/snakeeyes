From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.CAPI Require Import Reference PointerArray.
From SnakeEyes.CPython Require Import ReserveFields Payload MakeTpCallTuple
  VectorFields VectorDispatchFrame VectorDictFrame VectorDict SlotTpCallFrame
  SlotTpCallInvoke SlotTpCallModel PrependFrame PrependCopy Prepend PrependVector.
From SnakeEyes.Palladium Require Import PresenceGraph PresenceFailure PresenceCallName.
From SnakeEyes.Examples.CFunctions Require Import PresenceSlotName.

Local Open Scope nat_scope.

Module SlotVector.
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
    Local Notation plan := (Target 36 (Some 14)).

    (* One positional argument, equal to the borrowed name, no hidden
       offset cell. The call may change the type state and replace
       the class field before transferring the exception to the caller. *)
    Definition callback q :=
      (∀ m, receiver q 14 -∗ target m plan -∗
        mt_empty rt share -∗ nested initial None -∗
        ∃ fn info, vector_fields m (Some fn) info ∗
          (vector_fields m (Some fn) info -∗ ∀ stack u,
            ⌜val_to_Z u u64 = Some 1%Z⌝ -∗ pointer_array stack 1 [q] -∗
            WP vector_public (fn_loc fn) m stack u NULL_loc {{ r,
              ⌜r = val_of_loc NULL_loc⌝ ∗ pointer_array stack 1 [q] ∗
              receiver q 14 ∗ target m plan ∗ mt_empty rt share ∗
              nested changed (Some (error why)) }}))%I.

    Lemma implement env dict pack size thread q :
      pp_entries pack (st_prepend e) size -∗
      vk_entries nested owned env thread dict (pp_invoke pack) -∗
      pp_tuple (empty_tuple rt) 1 [] -∗ callback q -∗
      SlotName.chosen CallName.Direct why nested receiver owned target e thread share q.
    Proof.
      iIntros "Hpack Hdict Htuple Hcall" (m _) "Hq Htarget [_ Hcount] Hw".
      iDestruct ("Hcall" with "Hq Htarget Hcount Hw") as (fn info) "[Hfields Hbody]".
      iApply (wp_prepend_vector nested owned env dict pack thread (st_prepend e)
        size m q (empty_tuple rt) 1 [] _ ltac:(simpl; lia) with "Hpack Hdict Htuple").
      iExists fn,info. iFrame "Hfields". iIntros "Hfields" (stack u Hu) "_ Harray".
      iApply (wp_wand with "(Hbody Hfields [] Harray)"); first done.
      iIntros (r) "(-> & $ & Hq & Htarget & Hcount & Hw)".
      iExists (Raised (error why)),changed. iSplitL "Hw".
      { iFrame. iPureIntro. apply val_to_of_loc. }
      iIntros "Hnew". iFrame "Hq Htarget".
      iSplitL "Hcount"; first by iFrame.
      iSplit; first done. iExists (Raised (error why)),changed. by iFrame.
    Qed.
  End Name.
End SlotVector.
