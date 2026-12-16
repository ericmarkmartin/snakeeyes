From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import WideText Memory.
From SnakeEyes.CPython Require Import MemoryFrame MemoryTable MemoryApi WcslenModel
  UCS4Api MemoryGC WideCharFrame WideCharCall WideCharCheck WideCharValidate WideCharApi
  WideCharNul WideCharFinish WideCharString WideCharCopyApi.
From SnakeEyes.Examples.WideText Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_wide e links client api :
    fntbl_entry client (impl_client_wide api) -∗
    fntbl_entry api (wchar_export e false) -∗ wa_checks e -∗
    wc_classes model runtime receiver -∗ wc_rows model runtime receiver e links -∗
    wa_errors model runtime e false -∗ wide_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Hcheck Hclasses Hrows Herrors".
    iApply (wp_wide with "Hclient").
    by iApply (wp_PyUnicode_AsWideChar with "Hapi Hcheck Hclasses Hrows Herrors").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wa_link_memory e N rt tbl :
    fntbl_entry (wc_malloc e) (memory_body rt MemDomain MallocOp) -∗
    fntbl_entry (wc_free e) (memory_body rt MemDomain FreeOp) -∗ fixed_allocator N rt MemDomain tbl -∗
    malloc_callback (aligned_ticket token) MemDomain tbl -∗ free_callback token MemDomain tbl -∗
    fntbl_entry (wc_strlen e) wcslen_body -∗ wa_services token e.
  Proof.
    iIntros "Hmalloc Hfree #Htable Halloc Hdrop Hstrlen".
    iSplitR "Hmalloc Hfree Halloc Hdrop"; first by iApply (wcslen_model with "Hstrlen").
    iSplitL "Hfree Hdrop"; first by iApply (wp_free_api with "Hfree Htable Hdrop").
    by iApply (wp_malloc_api with "Hmalloc Htable Halloc").
  Qed.

  (* Both the allocation and the embedded-zero cleanup use the actual
     PyMem functions and the same allocator table. The domain callbacks
     and the diagnostic paths have separate contracts. *)
  Theorem wp_client_wide_copy e links client api N rt tbl :
    fntbl_entry client (impl_client_wide_copy api) -∗
    fntbl_entry api (wchar_export e true) -∗ wa_checks e -∗
    wc_classes model runtime receiver -∗ wc_rows model runtime receiver e links -∗
    wa_errors model runtime e true -∗
    fntbl_entry (wc_malloc e) (memory_body rt MemDomain MallocOp) -∗
    fntbl_entry (wc_free e) (memory_body rt MemDomain FreeOp) -∗ fixed_allocator N rt MemDomain tbl -∗
    malloc_callback (aligned_ticket token) MemDomain tbl -∗ free_callback token MemDomain tbl -∗
    fntbl_entry (wc_strlen e) wcslen_body -∗
    wa_commit model runtime -∗ wa_discard model runtime -∗ wa_nomemory model runtime e -∗
    ucs_failure model runtime EmbeddedNUL (wa_report e) -∗
    wide_copy_api model runtime receiver (token MemDomain) client.
  Proof.
    iIntros "Hclient Hapi Hcheck Hclasses Hrows Herrors Hmalloc Hfree Htable Halloc Hdrop
      Hstrlen Hcommit Hdiscard Hoom Hreport".
    iPoseProof (wa_link_memory with "Hmalloc Hfree Htable Halloc Hdrop Hstrlen") as "Hservices".
    iApply (wp_wide_copy with "Hclient").
    by iApply (wp_PyUnicode_AsWideCharString with "Hapi Hcheck Hclasses Hrows Herrors
      Hservices Hcommit Hdiscard Hoom Hreport").
  Qed.
End Clients.
