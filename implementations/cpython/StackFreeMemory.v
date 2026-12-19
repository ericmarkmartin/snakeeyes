From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Unary Binary PointerArray VectorArray.
From SnakeEyes.CPython Require Import VectorOneFrame ListSlots PrependMemory
  BoundVectorLoan StackFreeFrame.

Local Open Scope Z_scope.

Section Heap.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition sf_loan array q xs :=
    (pp_ticket token (array offset{void*}ₗ (-1)) (length xs) ∗
      (pointer_array array q xs -∗ pointer_array array 1 xs))%I.

  Lemma sf_lend array q xs :
    (q ≤ 1)%Qp -> pp_ticket token (array offset{void*}ₗ (-1)) (length xs) -∗
    pointer_array array 1 xs -∗ pointer_array array q xs ∗ sf_loan array q xs.
  Proof.
    iIntros (Hq) "Hticket Hxs".
    iDestruct (loan_array _ _ _ Hq with "Hxs") as "[$ Hrestore]".
    by iFrame.
  Qed.

  (* Reassemble the original allocation using the unconstrained bytes
     before the vector. This works even at zero length and does not
     require any argument to remain alive. *)
  Lemma sf_reclaim array q bytes xs :
    oa_scratch (array offset{void*}ₗ (-1)) bytes -∗
    pointer_array array q xs -∗ sf_loan array q xs -∗
    owned_block token MemDomain (array offset{void*}ₗ (-1)) (bytes ++ list_bytes xs).
  Proof.
    iIntros "(%Ha & %Hv & Hbytes) Hxs [Hticket Hback]".
    iPoseProof ("Hback" with "Hxs") as "Hxs".
    iPoseProof (heap_mapsto_loc_in_bounds with "Hbytes") as "#Hb".
    have Hstep : (array offset{void*}ₗ (-1)) offset{void*}ₗ 1 = array
      by rewrite offset_loc_offset_loc offset_loc_0.
    have Halign : has_layout_loc array void*.
    { rewrite -Hstep. by apply has_layout_loc_offset_loc; first exists 1. }
    rewrite /owned_block length_app list_bytes_length Hv heap_mapsto_app Hv
      -offset_loc_1 Hstep bc_bytes; last done.
    iFrame "Hbytes Hxs". iSplitL "Hticket".
    - replace (ly_size (void*) + 8 * length xs)%nat with (8 * S (length xs))%nat;
        first done. change (ly_size (void*)) with 8%nat. lia.
    - iApply (loc_in_bounds_offset with "Hb"); first done.
      + change (array.2 + -8 ≤ array.2). lia.
      + change (array.2 + 0 ≤ array.2 + -8 + 8). lia.
  Qed.

  Lemma wp_sf_tail e array q bytes xs names (R : iProp Σ) :
    fntbl_entry (sf_tail e) (sf_last e) -∗ free_api token MemDomain (sf_mem e) -∗
    oa_scratch (array offset{void*}ₗ (-1)) bytes -∗ pointer_array array q xs -∗
    sf_loan array q xs -∗ WP call_ptr (sf_dec e) names {{ _, R }} -∗
    WP call_pair (sf_tail e) array names {{ _, R }}.
  Proof.
    iIntros "Hfn Hfree Hword Hxs Hloan Hdec".
    iDestruct (sf_reclaim with "Hword Hxs Hloan") as "[Hticket Hblock]".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hblock") as "#Hb".
    iApply (wp__PyStack_UnpackDict_FreeNoDecRef with "Hfn Hb").
    iPoseProof (wp_free_block token MemDomain (sf_mem e) _ (bytes ++ list_bytes xs)
      with "Hfree [$Hticket $Hblock]") as "Hcall".
    iApply (wp_wand with "Hcall").
    by iIntros (v) "_".
  Qed.
End Heap.
