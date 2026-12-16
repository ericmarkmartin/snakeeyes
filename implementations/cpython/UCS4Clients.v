From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Unary Binary WideText Memory.
From SnakeEyes.CPython Require Import DiagnosticInternal UnicodeSized MemoryFrame MemoryTable MemoryApi
  MemoryGC UCS4Code UCS4Frame UCS4Api UCS4CopyApi.
From SnakeEyes.Examples.WideText Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* Both diagnostics read the same PyExc_SystemError cell. The short
     message needs no additional arguments to the formatting adapter. *)
  Lemma ucs_link_errors e d file bad :
    uc_system e = diag_cell d ->
    diagnostic_entries d bad -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d file 2536 (fail model BadArgument) -∗
    ucs_failure model runtime ShortBuffer (call_pair (uc_short e) (diag_system d) (uc_message e)) -∗
    ucs_errors model runtime e file bad.
  Proof.
    iIntros (Hcell) "#Hbad #Haccess #Hinstall #Hshort". iSplit.
    - iIntros "!>" (w) "Hw".
      by iApply (wp_internal_report _ _ _ _ 2536 _ _ ltac:(done)
        with "Hbad Haccess Hinstall Hw").
    - iIntros "!>" (w) "Hw". iDestruct "Haccess" as "[_ #Hsymbol]".
      iDestruct ("Hsymbol" with "Hw") as "[Hsym Hclose]".
      iEval (rewrite -Hcell) in "Hsym Hclose".
      iApply (wp_text_set with "Hsym"). iIntros "Hsym". by iApply ("Hshort" with "(Hclose Hsym)").
  Qed.

  Theorem wp_client_ucs4 e links d client api file bad core :
    uc_system e = diag_cell d ->
    fntbl_entry client (impl_client_ucs4 api) -∗
    fntbl_entry api (impl_PyUnicode_AsUCS4 file bad core) -∗ fntbl_entry core (ucs_body e) -∗
    ucs_rows model runtime receiver e links -∗
    diagnostic_entries d bad -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d file 2536 (fail model BadArgument) -∗
    ucs_failure model runtime ShortBuffer (call_pair (uc_short e) (diag_system d) (uc_message e)) -∗
    ucs4_api model runtime receiver client.
  Proof.
    iIntros (Hcell) "Hclient Hapi Hcore Hrows Hbad Haccess Hinstall Hshort".
    iApply (wp_ucs4 with "Hclient"). iApply (wp_ucs4_api with "Hapi Hcore Hrows").
    by iApply (ucs_link_errors _ _ _ _ Hcell with "Hbad Haccess Hinstall Hshort").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_client_ucs4_copy e links client api core :
    fntbl_entry client (impl_client_ucs4_copy api) -∗
    fntbl_entry api (impl_PyUnicode_AsUCS4Copy core) -∗ fntbl_entry core (ucs_body e) -∗
    ucs_rows model runtime receiver e links -∗
    malloc_api (aligned_ticket token) MemDomain (uc_malloc e) -∗
    ucs_commit model runtime -∗ ucs_nomemory model runtime e -∗
    copy_api model runtime receiver (token MemDomain) client.
  Proof.
    iIntros "Hclient Hapi Hcore Hrows Hmalloc Hcommit Hoom".
    iApply (wp_ucs4_copy with "Hclient").
    by iApply (wp_ucs4_copy_api with "Hapi Hcore Hrows Hmalloc Hcommit Hoom").
  Qed.

  (* The generated client loads the first unit even on the empty
     string. Its free goes through the same PyMem allocator table used
     by the copy worker. The domain callbacks remain explicit. *)
  Theorem wp_client_first e links client api core free N rt tbl h x s w :
    string_view (strings model) w x s ->
    fntbl_entry client (impl_client_first free api) -∗
    fntbl_entry api (impl_PyUnicode_AsUCS4Copy core) -∗ fntbl_entry core (ucs_body e) -∗
    ucs_rows model runtime receiver e links -∗
    fntbl_entry (uc_malloc e) (memory_body rt MemDomain MallocOp) -∗
    fntbl_entry free (memory_body rt MemDomain FreeOp) -∗ fixed_allocator N rt MemDomain tbl -∗
    malloc_callback (aligned_ticket token) MemDomain tbl -∗ free_callback token MemDomain tbl -∗
    ucs_commit model runtime -∗ ucs_nomemory model runtime e -∗
    receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ first_post model runtime receiver h x w }}.
  Proof.
    iIntros (Hs) "Hclient Hapi Hcore Hrows Hmalloc Hfree #Htable Halloc Hdrop Hcommit Hoom Hh Hw".
    iPoseProof (wp_malloc_api with "Hmalloc Htable Halloc") as "Hmalloc".
    iPoseProof (wp_free_api with "Hfree Htable Hdrop") as "Hfree".
    iApply (wp_first _ _ _ (token MemDomain) _ _ _ _ _ _ _ Hs
      with "Hclient [Hapi Hcore Hrows Hmalloc Hcommit Hoom] [Hfree] Hh Hw").
    - by iApply (wp_ucs4_copy_api with "Hapi Hcore Hrows Hmalloc Hcommit Hoom").
    - by iApply (wide_copy_free with "Hfree").
  Qed.
End Clients.
