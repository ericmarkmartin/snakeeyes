From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListGrowth ListResizeFrame
  ListAppendFull ListSlots.

Local Open Scope Z_scope.

Section ListReallocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The two alternatives can use the same linear state. The diagnostic
     runs only on failure. On success the old bytes become the prefix
     of the new allocation, even when the allocator moves the block. *)
  Lemma resized_list_from_memory e base n xs q (R S : iProp Σ) :
    n = Z.of_nat (length xs) -> 0 < n+1 ≤ max_int i64 ->
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    list_slots token base xs n -∗ (resize_report e R ∧ S) -∗
    resized_list e base n (list_slots token base xs n ∗ R)
      (λ fresh, (fresh offset{void*}ₗ n) ↦ val_of_loc q -∗
        list_slots token fresh (xs ++ [q]) (grown_slots (n+1)) ∗ S).
  Proof.
    iIntros (Hn Hx) "#Hapi Hslots Hcase".
    rewrite /resized_list /resize_request.
    destruct (decide (fits_slots (grown_slots (n+1)))) as [Hfit|Hbig].
    - iIntros (v Hv). iDestruct "Hslots" as (old Hbefore) "Hold".
      iPoseProof ("Hapi" $! base v old (grown_slots (n+1)*8)%Z with "[] Hold") as "Hcall";
        first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
      iDestruct "Hresult" as (fresh Hr) "[[-> Hold]|Hnew]".
      + iExists NULL_loc. iSplit; first done.
        rewrite /resize_effect decide_True; last done.
        iDestruct "Hcase" as "[Hreport _]". iApply (wp_wand with "Hreport").
        iIntros (ignored) "HR". iFrame "HR". iExists old. by iFrame.
      + iDestruct "Hnew" as (data [Hnz Hresize]) "[Hticket Hdata]".
        iExists fresh. iSplit; first done. rewrite /resize_effect decide_False; last done.
        iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hdata") as "#Hfresh". iFrame "Hfresh".
        have Hroom : n < grown_slots (n+1).
        { destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & ?). lia. }
        have Hcontents := larger_list_contents _ _ _ _ _ Hbefore Hroom Hresize.
        iAssert (list_slots token fresh xs (grown_slots (n+1))) with "[Hticket Hdata]" as "Hslots".
        { iExists (Some data). iSplit; first done. by iFrame. }
        iDestruct (list_slots_next _ _ _ _ q with "Hslots") as "[Hslot Hclose]"; first lia.
        iDestruct "Hcase" as "[_ HS]". rewrite Hn. iFrame "Hslot".
        iIntros "Hq". iFrame "HS". by iApply "Hclose".
    - iDestruct "Hcase" as "[Hreport _]". iApply (wp_wand with "Hreport").
      iIntros (ignored) "HR". by iFrame.
  Qed.
End ListReallocation.
