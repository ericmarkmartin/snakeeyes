From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Memory PointerArray.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListSlotArray ListSlotUpdate.

Local Open Scope Z_scope.

Section InsertSlots.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Shift needs both the old contents and one uninitialized cell.
     Closing after an insertion may change every initialized cell. *)
  Lemma list_slots_extend base xs cap :
    Z.of_nat (length xs) < cap ->
    list_slots token base xs cap -∗
    pointer_array base 1 xs ∗ (base offset{void*}ₗ length xs) ↦|void*| ∗
    (∀ ys, ⌜length ys = S (length xs)⌝ -∗ pointer_array base 1 ys -∗
      list_slots token base ys cap).
  Proof.
    iIntros (Hroom) "Hslots". iDestruct "Hslots" as (old [_ Hdata]) "Hblock".
    destruct old as [data|]; last by destruct Hdata; lia.
    destruct Hdata as [Hlength [tail ->]].
    iDestruct "Hblock" as "([%Hbase Hticket] & Hdata)".
    have Hlen : (8 ≤ length tail)%nat.
    { rewrite length_app list_bytes_length in Hlength. lia. }
    have Hslot : (base +ₗ length (list_bytes xs)) = base offset{void*}ₗ length xs.
    { rewrite list_bytes_length /offset_loc Nat2Z.inj_mul. done. }
    have Htake : length (take 8 tail) = 8%nat by rewrite length_take; lia.
    iEval (rewrite heap_mapsto_app Hslot) in "Hdata". iDestruct "Hdata" as "[Hprefix Htail]".
    iAssert ((base offset{void*}ₗ length xs) ↦ (take 8 tail ++ drop 8 tail))%I
      with "[Htail]" as "Htail"; first by rewrite take_drop.
    iEval (rewrite heap_mapsto_app Htake) in "Htail".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hprefix") as "#Hb".
    iDestruct (list_bytes_readonly _ _ Hbase with "Hprefix") as "[$ _]".
    iDestruct "Htail" as "[Hslot Hrest]". iSplitL "Hslot".
    - iExists (take 8 tail). iFrame. iSplit; first done.
      iPureIntro. by apply has_layout_loc_offset_loc; first exists 1.
    - iIntros (ys Hys) "Harray".
      set data := (list_bytes ys ++ drop 8 tail)%list.
      have Hsame : length data = length (list_bytes xs ++ tail).
      { rewrite /data !length_app !list_bytes_length length_drop. lia. }
      iExists (Some data). iSplit.
      { iPureIntro. split; first lia. split; first by rewrite Hsame. by exists (drop 8 tail). }
      iPoseProof (list_bytes_write with "Hb Harray") as "Hprefix".
      rewrite /= /owned_block /aligned_ticket Hsame. iFrame "Hticket". iSplit; first done.
      rewrite /data heap_mapsto_app. iFrame "Hprefix".
      have Hnext : (base +ₗ length (list_bytes ys)) = (base offset{void*}ₗ length xs) +ₗ 8%nat.
      { rewrite -Hslot shift_loc_assoc_nat !list_bytes_length. f_equal. lia. }
      by rewrite Hnext.
  Qed.
End InsertSlots.
