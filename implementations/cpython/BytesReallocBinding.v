From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryApi MemoryGC ReallocResult
  BytesNewFrame BytesReallocFrame BytesReallocDispatch BytesReallocInit
  BytesReallocMemory BytesReallocUnique.
Require SnakeEyes.CPython.TupleNewCode.

Section Bind.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_memory_code e N tbl :=
    let rt := bn_runtime (br_new e) in
    (fntbl_entry (br_realloc e) (memory_body rt ObjectDomain ReallocOp) ∗
     fntbl_entry (br_free e) (memory_body rt ObjectDomain FreeOp) ∗
     fixed_allocator N rt ObjectDomain tbl ∗
     free_callback (aligned_ticket token) ObjectDomain tbl)%I.

  (* The ordinary realloc contract suffices for a caller testing *pv
     for NULL, without comparing its byte-level representation. *)
  Lemma br_memory_general e N tbl :
    br_memory_code e N tbl -∗ realloc_callback (aligned_ticket token) ObjectDomain tbl -∗
    br_allocator token false e.
  Proof.
    iIntros "(Halloc & Hfree & #Htable & Hrelease) Hresize".
    iSplitL "Halloc Hresize".
    - iApply realloc_result_general. by iApply (wp_realloc_api with "Halloc Htable Hresize").
    - by iApply (wp_free_api with "Hfree Htable Hrelease").
  Qed.

  Lemma br_memory_canonical e N tbl :
    br_memory_code e N tbl -∗ realloc_canonical_callback (aligned_ticket token) ObjectDomain tbl -∗
    br_allocator token true e.
  Proof.
    iIntros "(Halloc & Hfree & #Htable & Hrelease) Hresize". iSplitL "Halloc Hresize".
    - by iApply (wp_realloc_canonical with "Halloc Htable Hresize").
    - by iApply (wp_free_api with "Hfree Htable Hrelease").
  Qed.

  Definition br_bound e api get_size N tbl :=
    (br_entries e api get_size ∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT ∗
      br_initializers e ∗ br_memory_code e N tbl ∗
      realloc_canonical_callback (aligned_ticket token) ObjectDomain tbl)%I.

  Lemma br_bind e api get_size N tbl :
    br_bound e api get_size N tbl -∗ br_services token true e api get_size.
  Proof.
    iIntros "(Hget & Hcount & Hinit & Hmem & Hcb)".
    iFrame "Hget Hcount Hinit". by iApply (br_memory_canonical with "Hmem Hcb").
  Qed.
End Bind.
