From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory BufferLayout.
From SnakeEyes.CPython Require Import GCHeader Immortal ObjectDropType
  ByteArrayNewCode ByteArrayExports ByteArrayNewRow ByteArrayDrop
  ByteArrayDropData ByteArrayDropBlocks.

Local Open Scope Z_scope.

Section Reclaim.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_dispose p :=
    (array_unused p ∗ array_exports p 0 ∗
      ∃ base, pointer_cell (p +ₗ 32) base ∗
        if decide (base = NULL_loc) then emp else
          ∃ raw, owned_block token MemDomain base raw)%I.

  Lemma dispose_array_row p n data :
    array_data_length n data -> array_row token p n data -∗ array_dispose p.
  Proof.
    iIntros (Hlen) "(%base & Hrow & Hbuf)".
    iDestruct (unused_array_record with "Hrow") as "($ & Hbase & $)".
    iExists base. iFrame "Hbase". destruct (decide (base = NULL_loc)); first done.
    destruct (decide (n = 0%nat)) as [->|Hpos].
    { iDestruct "Hbuf" as %Heq. contradiction. }
    iApply (close_array_buffer with "Hbuf"); [done|lia].
  Qed.

  (* With no active exports, reclaim the optional backing block in
     the memory domain and the complete 56-byte instance through
     tp_free in the object domain. *)
  Lemma reclaim_array e p t free :
    has_layout_loc p void* ->
    fntbl_entry (ad_get e) impl_Py_TYPE -∗
    free_api token MemDomain (ad_mem e) -∗ free_api token ObjectDomain free -∗
    token ObjectDomain p 56 -∗ full_count p 0 1 -∗ type_word p t -∗ free_slot t free -∗
    array_dispose p -∗ array_drop_data e p (free_slot t free).
  Proof.
    iIntros (Hp) "Hget Hmem Hobj Hticket Hzero Htype Hfree
      (Hunused & [#Hbound Hexports] & %base & Hcell & Hblock)".
    iExists base. iFrame "Hbound Hcell".
    iAssert (pointer_cell (p +ₗ 32) base -∗ array_free e p (free_slot t free))%I
      with "[-Hmem Hblock]" as "Hfinish".
    { iIntros "Hcell". iExists t, free. iFrame "Hget Htype Hfree".
      iIntros "Htype Hfree".
      iPoseProof (close_array_tail with "Hunused Hcell [$Hbound $Hexports]") as "Hblank".
      iDestruct (close_array_object _ _ _ Hp with "Hticket Hzero Htype Hblank") as (raw) "Hraw".
      iPoseProof (wp_free_block with "Hobj Hraw") as "Hcall".
      iApply (wp_wand with "Hcall"). by iIntros (r) "_". }
    destruct (decide (base = NULL_loc)) as [->|Hnz].
    - iFrame "Hfinish". iApply wp_if_precond_null.
    - iDestruct "Hblock" as (raw) "Hraw".
      iAssert (loc_in_bounds base 0) as "#Hbase".
      { iDestruct "Hraw" as "[_ Hbytes]". by iApply heap_mapsto_loc_in_bounds_0. }
      iSplitR; first by iApply wp_if_precond_alloc. iIntros "Hcell".
      iPoseProof (wp_free_block with "Hmem Hraw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "_". by iApply "Hfinish".
  Qed.
End Reclaim.
