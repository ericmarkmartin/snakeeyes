From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory PointerArray.
From SnakeEyes.CPython Require Import MemoryGC ListSlots.

Local Open Scope Z_scope.

Section Array.
  Context `{!refinedcG Σ}.

  Lemma list_bytes_readonly base xs :
    has_layout_loc base void* -> base ↦ list_bytes xs -∗
    pointer_array base 1 xs ∗ (pointer_array base 1 xs -∗ base ↦ list_bytes xs).
  Proof.
    revert base. induction xs as [|q xs IH]; intros base Hbase.
    - iIntros "H". iSplit; first done. by iIntros "_".
    - cbn [list_bytes]. rewrite heap_mapsto_app pointer_array_cons.
      have Hlen : length (val_of_loc q) = ly_size (void*) by apply val_of_loc_n_length.
      rewrite Hlen -offset_loc_1. iIntros "[Hq Hxs]".
      iDestruct (IH with "Hxs") as "[Harray Hclose]".
      { by apply has_layout_loc_offset_loc; first exists 1. }
      iFrame "Hq Harray". iSplit; first done.
      iIntros "(_ & $ & Harray)". by iApply "Hclose".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Neither the capacity tail nor the Mem-domain ticket is exposed to
     readers. The returned continuation restores the complete allocation. *)
  Lemma list_slots_readonly base xs cap :
    list_slots token base xs cap -∗
    pointer_array base 1 xs ∗ (pointer_array base 1 xs -∗ list_slots token base xs cap).
  Proof.
    iDestruct 1 as (old Hcontents) "Hblock".
    destruct old as [data|].
    - iDestruct "Hblock" as "([%Hbase Hticket] & Hdata)".
      destruct (proj2 (proj2 Hcontents)) as [tail Heq]. subst data.
      iEval (rewrite heap_mapsto_app) in "Hdata". iDestruct "Hdata" as "[Hprefix Htail]".
      iDestruct (list_bytes_readonly _ _ Hbase with "Hprefix") as "[$ Hclose]".
      iIntros "Harray". iExists (Some (list_bytes xs ++ tail)%list). iSplit; first done.
      iPoseProof ("Hclose" with "Harray") as "Hprefix".
      rewrite /= /owned_block /aligned_ticket heap_mapsto_app. by iFrame.
    - destruct (proj2 Hcontents) as [-> _]. iSplit; first done.
      iIntros "_". iExists None. by iFrame.
  Qed.
End Array.
