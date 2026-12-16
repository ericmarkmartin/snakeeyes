From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC MemoryFrame MemoryTable MemoryApi
  ObjectRelease UnicodeNewFrame UnicodeAllocator UTF8FillFrame UTF8FillInstall UTF8FillResult
  BytesWriter BytesResizeFrame BytesNewFrame BytesNewInit BytesTemporary.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The very same object-domain table services Unicode creation and
     the temporary bytes allocation. The UTF-8 cache has its own table
     in the Mem domain. *)
  Definition latin_allocators f d e N tbl M mem :=
    (fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) ∗
      fntbl_entry (re_free e) (memory_body (bn_runtime d) ObjectDomain FreeOp) ∗
      fixed_allocator N (bn_runtime d) ObjectDomain tbl ∗
      malloc_callback (aligned_ticket token) ObjectDomain tbl ∗
      free_callback (aligned_ticket token) ObjectDomain tbl ∗
      fntbl_entry (fe_malloc f) (memory_body (bn_runtime d) MemDomain MallocOp) ∗
      fixed_allocator M (bn_runtime d) MemDomain mem ∗ malloc_callback token MemDomain mem)%I.

  Definition latin_temporaries f w g d e :=
    (growth_entries f w g ∗ cache_setters f ∗
      fntbl_entry (ge_new_bytes g) (bytes_new_body d) ∗
      fntbl_entry (bn_size d) (bytes_size_body d) ∗ bytes_initializer d ∗
      release_entries (we_dec w) (bn_runtime d) e)%I.

  Lemma latin_dispatch f w g d e N tbl M mem :
    latin_allocators f d e N tbl M mem -∗ latin_temporaries f w g d e -∗
    temporary_entries token f w g d e ∗ fill_services token f.
  Proof.
    iIntros "(Halloc & Hfree & Hobjects & Hmalloc & Hdrop & Hget & Hmem & Hcb)".
    iIntros "(#Hg & Hset & Hnew & Hsize & Hinit & Hrelease)".
    iSplitL "Halloc Hfree Hobjects Hmalloc Hdrop Hnew Hsize Hinit Hrelease".
    - by iApply (temporary_dispatch with "Hg Hnew Hsize Hinit Halloc Hrelease Hfree Hobjects Hmalloc Hdrop").
    - iPoseProof "Hg" as "(_ & _ & _ & #Hbytes & #Hcopy & _)".
      iFrame "Hbytes Hcopy Hset". by iApply (wp_malloc_api with "Hget Hmem Hcb").
  Qed.

  Lemma latin_unicode_malloc new f d e N tbl M mem :
    nu_malloc new = bn_alloc d -> latin_allocators f d e N tbl M mem -∗
    unicode_malloc token N (bn_runtime d) tbl new.
  Proof.
    iIntros (Heq) "(Halloc & _ & Hobjects & Hmalloc & _)". rewrite /unicode_malloc Heq.
    by iFrame.
  Qed.
End Dispatch.
