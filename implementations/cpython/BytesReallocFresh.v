From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import ReserveCells BufferStorage Increment
  UTF8FillCode MemCopyModel BytesNewFrame BytesNewRow BytesNewMemory
  BytesNewAllocate BytesNewSize BytesReallocFrame BytesReallocUnpack
  BytesRealloc BytesReallocSize BytesReallocCopy.

Local Open Scope Z_scope.

Section Fresh.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ) (Err R : iProp Σ).

  Definition br_fresh e pv n xs refs Err R :=
    ((br_null false pv ∗ Err ∗ low_count (bn_type (br_new e)) refs) ∨
      ∃ q, pointer_word pv q ∗ bytes_record token (br_new e) q n ∗ br_payload q xs n ∗
        low_count (bn_type (br_new e)) (incremented refs) ∗ R)%I.

  Definition br_source (copy : bool) p r xs :=
    (if copy then (p +ₗ 32) ↦{r} xs else ⌜xs = []⌝)%I.

  Definition br_copy_entries e p (copy : bool) :=
    (if copy then fntbl_entry (br_start e) impl_PyBytes_AS_STRING ∗
      fntbl_entry (bn_copy (br_new e)) memcpy_body ∗ loc_in_bounds p 40
     else emp)%I.

  Lemma br_empty_room q n :
    loc_in_bounds q 40 -∗ byte_block (q +ₗ 32) n -∗ br_payload q [] n.
  Proof.
    iIntros "#Hbound Hroom".
    rewrite /br_payload heap_mapsto_nil length_nil shift_loc_0 Nat.sub_0_r.
    iFrame. iApply (loc_in_bounds_offset with "Hbound"); [done| |]; destruct q; simpl; lia.
  Qed.

  (* An empty input goes directly to the allocation call, even if it
     has one reference. A shared nonempty input takes the copy path.
     In both cases the original fields can be returned to the release. *)
  Lemma br_allocate_fresh e s copy pv n p r xs refs Err R Φ :
    (0 < n)%nat -> (length xs ≤ n)%nat ->
    bytes_size_entries token (br_new e) -∗ bytes_bounds token n -∗
    low_count (bn_type (br_new e)) refs -∗ bytes_paths (br_new e) n Err R -∗
    br_copy_entries e p copy -∗ br_source copy p r xs -∗
    (br_source copy p r xs -∗ br_fresh e pv n xs refs Err R -∗ br_decrement e pv p Φ) -∗
    br_allocate e s copy pv (Z.of_nat n) p (Z.of_nat (length xs)) Φ.
  Proof.
    iIntros (Hn Hlen) "Hsize Hbounds Htype Hpaths Hcopy Hsrc Hdrop".
    iIntros (v Hv).
    iPoseProof (wp__PyBytes_FromSize _ _ _ _ _ _ _ Hv Hn
      with "Hsize Hbounds Htype Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[[%Hu Herr]|(%q & %Hu & Hvalid & Hfresh)]".
    - iLeft. iSplit; first done. iIntros "Hp".
      iApply ("Hdrop" with "Hsrc"). iLeft. by iFrame.
    - iRight. iExists q. iSplit; first done. iFrame "Hvalid". iIntros "Hp".
      iDestruct "Hfresh" as "[(Hrecord & Hroom) Hrest]".
      iAssert (loc_in_bounds q 40) as "#Hq".
      { by iDestruct "Hrecord" as "((_ & $ & _) & _)". }
      destruct copy.
      + iDestruct "Hcopy" as "(Hstart & Hcopy & Hb)". iIntros "Hs".
        iApply (wps_br_copy _ _ _ _ _ _ _ _ _ Hlen
          with "Hstart Hcopy Hb Hq Hs Hp Hsrc Hroom").
        iIntros "Hp Hsrc Hpayload".
        iApply ("Hdrop" with "Hsrc"). iRight. iExists q. by iFrame.
      + iDestruct "Hsrc" as %->. iApply ("Hdrop" with "[]"); first done.
        iRight. iExists q. iFrame. by iApply (br_empty_room with "Hq Hroom").
  Qed.
End Fresh.
