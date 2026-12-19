From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Unary.
From SnakeEyes.CPython Require Import Identity GCAllocRaw MemoryGC PrependFrame PrependRelease.

Local Open Scope Z_scope.

Section Heap.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition pp_ticket s n := token MemDomain s (8 * S n)%nat.

  (* Full array permissions give a first occupied byte. This suffices
     for Caesium's comparison of addresses even when allocation
     identities differ. *)
  Lemma pp_occupied s n : word_array s (S n) -∗ occupied s.
  Proof.
    iIntros "Hs". iDestruct (word_array_cons with "Hs") as "[Hfirst _]".
    iDestruct "Hfirst" as (v Hv _) "Hfirst".
    destruct v as [|b bs]; first discriminate.
    change (b :: bs) with ([b] ++ bs)%list. rewrite heap_mapsto_app.
    iExists b. by iDestruct "Hfirst" as "[$ _]".
  Qed.

  Lemma pp_free_heap e f s n R :
    free_api token MemDomain (pp_free e) -∗ pp_ticket s n -∗
    word_array s (S n) -∗ pp_small f ↦|mk_array_layout void* 5| -∗
    R -∗ pp_release e f s R.
  Proof.
    iIntros "#Hfree Hticket Hheap Hsmall HR".
    iAssert (⌜s.2 ≠ (pp_small f).2⌝)%I as %Hne.
    { iApply (occupied_separate with "[Hheap] [Hsmall]").
      - by iApply (pp_occupied _ n with "Hheap").
      - by iApply (pp_occupied _ 4 with "Hsmall"). }
    iDestruct "Hheap" as (bytes Hv Hs) "Hheap".
    iDestruct "Hsmall" as (old Hold Hsmall) "Hsmall".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hheap") as "#Hbase".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hsmall") as "#Hlocal".
    iFrame "Hbase Hlocal". iSplit.
    { iApply (heap_mapsto_alive with "Hheap").
      change (length bytes = 8 * S n)%nat in Hv. lia. }
    iSplit; first by iApply (heap_mapsto_alive with "Hsmall"); rewrite Hold.
    iSplitL "Hsmall"; first by iExists old; iFrame.
    rewrite bool_decide_true; last done.
    iPoseProof (wp_free_block token MemDomain (pp_free e) s bytes
      with "Hfree [Hticket Hheap]") as "H".
    { iFrame "Hheap". rewrite Hv. done. }
    iApply (wp_wand with "H"). by iIntros (ignored) "_".
  Qed.

  Lemma wp_pointer_storage (api : loc) bytes n :
    val_to_Z bytes u64 = Some (Z.of_nat (8 * S n)%nat) ->
    malloc_api (aligned_ticket token) MemDomain api -∗
    WP Call (Val api) [Val bytes] {{ r,
      ∃ s, ⌜val_to_loc r = Some s⌝ ∗
        (⌜s = NULL_loc⌝ ∨ ⌜s ≠ NULL_loc⌝ ∗ pp_ticket s n ∗ word_array s (S n)) }}.
  Proof.
    iIntros (Hbytes) "#Hmalloc".
    iPoseProof ("Hmalloc" $! bytes (Z.of_nat (8 * S n)%nat) with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (s Hr) "H". iExists s. iSplit; first done.
    iDestruct "H" as "[->|Hdata]"; first by iLeft.
    iDestruct "Hdata" as (data [Hnz [_ [Hlen _]]]) "[[%Hl Hticket] Hbytes]".
    apply Nat2Z.inj in Hlen. iEval (rewrite Hlen) in "Hticket".
    iRight. iSplit; first done. iFrame "Hticket".
    iExists data. by iFrame.
  Qed.

  Lemma wp_pp_storage e bytes n :
    val_to_Z bytes u64 = Some (Z.of_nat (8 * S n)%nat) ->
    malloc_api (aligned_ticket token) MemDomain (pp_alloc e) -∗
    WP Call (Val (pp_alloc e)) [Val bytes] {{ r,
      ∃ s, ⌜val_to_loc r = Some s⌝ ∗
        (⌜s = NULL_loc⌝ ∨ ⌜s ≠ NULL_loc⌝ ∗ pp_ticket s n ∗ word_array s (S n)) }}.
  Proof. apply wp_pointer_storage. Qed.
End Heap.
