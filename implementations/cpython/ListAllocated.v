From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary Memory.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Increment CountWord MemoryGC
  ListCells ListTake ListAppend ListGrowth ListResizeFrame ListRollback ListGrow ListAppendFull
  ListSlots ListReallocApi.

Local Open Scope Z_scope.

Definition after_capacity n cap := if decide (n < cap) then cap else grown_slots (n+1).

Section AllocatedList.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  Definition append_allocated_post p t flags q k base xs n cap R S v : iProp Σ :=
    (object_type p t ∗ type_flags t flags ∗ upper_half q ∗
      ((⌜v = i2v (-1) i32 ∧ cap = n⌝ ∗ low_count q (rollback_count k) ∗
        list_header p base n cap ∗ list_slots token base xs cap ∗ R) ∨
       (⌜v = i2v 0 i32⌝ ∗ low_count q (incremented k) ∗
        ∃ fresh, ⌜n < cap -> fresh = base⌝ ∗
          list_header p fresh (n+1) (after_capacity n cap) ∗
          list_slots token fresh (xs ++ [q]) (after_capacity n cap) ∗ S)))%I.

  Theorem wp_PyList_Append_allocated env e api p t flags q k base xs n cap R S :
    feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 -> 0 < n+1 ≤ max_int i64 ->
    n = Z.of_nat (length xs) ->
    append_entries env api -∗ grow_entries env e -∗ rollback_entries e k -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    object_type p t -∗ type_flags t flags -∗ low_count q k -∗ upper_half q -∗
    list_header p base n cap -∗ list_slots token base xs cap -∗ (resize_report e R ∧ S) -∗
    WP call_pair api p q {{ append_allocated_post p t flags q k base xs n cap R S }}.
  Proof.
    iIntros (Hflag Hk Hx Hn) "#Hentries #Hgrow Hrollback #Hapi Hp Hflags Hcount Hhi
      Hheader Hslots Hcase".
    iDestruct (list_slots_fit with "Hslots") as %Hfit.
    destruct (decide (n < cap)) as [Hroom|Hfull].
    - iDestruct "Hheader" as "(Hn & Hcap & Hitems)".
      iDestruct (list_slots_next _ _ _ _ q with "Hslots") as "[Hslot Hclose]"; first lia.
      iEval (rewrite -Hn) in "Hslot Hclose".
      iPoseProof (wp_PyList_Append_spare_exact env api p t flags q k n cap base Hflag ltac:(lia)
        with "Hentries Hp Hflags Hcount Hn Hcap Hitems Hslot") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hp & Hflags & Hcount & Hn & Hcap & Hitems & Hslot)".
      iDestruct "Hcase" as "[_ HS]". rewrite /append_allocated_post. iFrame "Hp Hflags Hhi".
      iRight. iSplit; first done.
      iFrame "Hcount". iExists base. iSplit; first done.
      rewrite /after_capacity decide_True; last done. iFrame "Hn Hcap Hitems HS". by iApply "Hclose".
    - have -> : cap = n by lia.
      iPoseProof (resized_list_from_memory _ _ _ _ _ q _ _ Hn Hx
        with "Hapi Hslots Hcase") as "Hrequest".
      iPoseProof (wp_PyList_Append_full _ _ _ _ _ _ _ _ _ _ _ _ Hflag Hk Hx
        with "Hentries Hgrow Hrollback Hp Hflags Hcount Hhi Hheader Hrequest") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hflags & Hresult)".
      rewrite /append_allocated_post. iFrame "Hp Hflags".
      iDestruct "Hresult" as "[(-> & Hheader & Hcount & Hhi & Hslots & HR)|[-> Hfresh]]".
      + iFrame "Hhi". iLeft. by iFrame.
      + iDestruct "Hfresh" as (fresh) "(Hheader & Hslot & Hcount & Hhi & Hclose)".
        iFrame "Hhi". iRight. iSplit; first done. iFrame "Hcount".
        iExists fresh. iSplit; first by iPureIntro; lia.
        rewrite /after_capacity decide_False; last lia.
        iFrame "Hheader". by iApply "Hclose".
  Qed.
End AllocatedList.
