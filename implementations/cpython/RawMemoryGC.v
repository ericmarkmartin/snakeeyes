From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import CFunctionFrame GCNewFrame GCTrackFrame GCAllocFrame
  MemoryTable MemoryFrame MemoryApi MemoryGC RawMemoryCode RawMemoryBlock RawMemoryApi
  ReserveState ReserveLink ReserveAllocation ReserveConstructor.

Section GC.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma aligned_raw_ticket d p n :
    raw_ticket (aligned_ticket token) d p n ⊣⊢ aligned_ticket (raw_ticket token) d p n.
  Proof.
    destruct n; last done. iSplit.
    - iIntros "H". iDestruct "H" as (b) "[[%Halign Ht] Hb]".
      iSplit; first done. by iExists b; iFrame.
    - iIntros "[%Halign H]". iDestruct "H" as (b) "[Ht Hb]".
      iExists b. by iFrame.
  Qed.

  Lemma wp_aligned_callback tbl api :
    fntbl_entry (mem_malloc tbl) (impl__PyMem_RawMalloc api) -∗
    libc_malloc (aligned_ticket token) ObjectDomain api -∗
    malloc_callback (aligned_ticket (raw_ticket token)) ObjectDomain tbl.
  Proof.
    iIntros "Hfn Hlib".
    iPoseProof (wp_raw_malloc with "Hfn Hlib") as "#Hraw".
    iIntros "!>" (v n Hv Hn).
    iApply (wp_wand with "(Hraw [//] [//])"). iIntros (r) "H".
    iDestruct "H" as (p Hp) "[Hnull|Hblock]".
    - iExists p. iSplit; first done. by iLeft.
    - iExists p. iSplit; first done. iRight.
      iDestruct "Hblock" as (data Halloc) "[Ht Hb]".
      iEval (rewrite aligned_raw_ticket) in "Ht". iExists data. by iFrame.
  Qed.

  (* For an interpreter configured with the malloc allocator this
     supplies the code premise of wp_create_echo_reserved. *)
  Theorem creation_code_raw e c d t interp f g a xdec dec inc init sched b get_type
      collecting word N tbl api :
    gc_new_entries g (gc_new f) -∗ track_entries c (gc_track f) -∗
    recovery_code e c d a g xdec dec inc init -∗
    link_service c t interp collecting word a sched b get_type -∗
    fntbl_entry (object_malloc a) (memory_body (reserve_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (reserve_runtime d) ObjectDomain tbl -∗
    fntbl_entry (mem_malloc tbl) (impl__PyMem_RawMalloc api) -∗
    libc_malloc (aligned_ticket token) ObjectDomain api -∗
    creation_code (raw_ticket token) collecting word e c d t interp f g.
  Proof.
    iIntros "Hgc Htrack Hrecovery Hlink Hmalloc Htable Hfn Hlib".
    iFrame "Hgc Htrack". iExists a, xdec, dec, inc, init, sched, b, get_type, N, tbl.
    iFrame "Hrecovery Hlink Hmalloc Htable". by iApply (wp_aligned_callback with "Hfn Hlib").
  Qed.
End GC.
