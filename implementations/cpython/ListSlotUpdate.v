From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory PointerArray.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListSlotArray.

Local Open Scope Z_scope.

Section Array.
  Context `{!refinedcG Σ}.

  Lemma list_bytes_write base xs :
    loc_in_bounds base 0 -∗ pointer_array base 1 xs -∗ base ↦ list_bytes xs.
  Proof.
    revert base. induction xs as [|q xs IH]; intros base.
    - by rewrite /= heap_mapsto_nil; iIntros "$ _".
    - cbn [list_bytes]. rewrite heap_mapsto_app pointer_array_cons.
      have Hlen : length (val_of_loc q) = ly_size (void*) by apply val_of_loc_n_length.
      rewrite Hlen -offset_loc_1. iIntros "_ (_ & Hq & Hxs)".
      iPoseProof (heap_mapsto_loc_in_bounds with "Hq") as "#Hbound".
      iFrame "Hq". iApply (IH with "[] Hxs").
      iEval (rewrite Hlen -(Nat.add_0_r (ly_size (void*))) -loc_in_bounds_split
        -offset_loc_1) in "Hbound". iDestruct "Hbound" as "[_ $]".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A length-preserving write keeps the domain ticket and every
     uninitialized spare byte. The empty null allocation is permitted. *)
  Lemma list_slots_modify base xs cap :
    list_slots token base xs cap -∗ pointer_array base 1 xs ∗
    (∀ ys, ⌜length ys = length xs⌝ -∗ pointer_array base 1 ys -∗ list_slots token base ys cap).
  Proof.
    iDestruct 1 as (old Hcontents) "Hblock".
    destruct old as [data|].
    - iDestruct "Hblock" as "([%Hbase Hticket] & Hdata)".
      destruct Hcontents as [Hfit [Hlen [tail ->]]].
      iEval (rewrite heap_mapsto_app) in "Hdata". iDestruct "Hdata" as "[Hprefix Htail]".
      iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hprefix") as "#Hb".
      iDestruct (list_bytes_readonly _ _ Hbase with "Hprefix") as "[$ _]".
      iIntros (ys Hys) "Harray".
      have Hsame : length (list_bytes ys) = length (list_bytes xs)
        by rewrite !list_bytes_length Hys.
      iExists (Some (list_bytes ys ++ tail)%list). iSplit.
      { iPureIntro. split; first lia. split; last by exists tail.
        by rewrite length_app Hsame -length_app. }
      iPoseProof (list_bytes_write with "Hb Harray") as "Hprefix".
      rewrite /= /owned_block /aligned_ticket heap_mapsto_app.
      have Hticket : length (list_bytes ys ++ tail) = length (list_bytes xs ++ tail)
        by rewrite !length_app Hsame.
      rewrite Hticket Hsame. by iFrame.
    - destruct (proj2 Hcontents) as [-> _]. iSplit; first done.
      iIntros (ys Hys) "_". destruct ys; last done. iExists None. by iFrame.
  Qed.
End Array.
