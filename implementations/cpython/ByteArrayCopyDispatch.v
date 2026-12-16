From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryApi MemCopyModel
  ObjectNewBody ObjectNew ObjectRelease ByteArrayNewFrame ByteArrayNewFinish
  ByteArrayNewCopy ByteArrayNew ByteArrayNewHeader ByteArrayDrop
  ByteArrayNewRelease ByteArrayGrantApi.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_calls e api r d :=
    (fntbl_entry api (array_new_body e) ∗ array_set_size e ∗
      fntbl_entry (an_copy e) memcpy_body ∗
      fixed_new_entries (an_object e) (an_new e) ∗
      array_grant_api token (on_malloc (an_object e)) ∗
      malloc_api token MemDomain (an_malloc e) ∗
      array_release_services token (an_dec e) (array_rt e) r d)%I.

  (* The two allocator domains use independent tables and tickets.
     Only the object-domain callback needs the initial zero word. *)
  Lemma dispatch_array_calls e api r d No tobj Nm tm :
    fntbl_entry api (array_new_body e) -∗ array_set_size e -∗
    fntbl_entry (an_copy e) memcpy_body -∗
    fixed_new_entries (an_object e) (an_new e) -∗
    array_release_entries (an_dec e) (array_rt e) r d -∗
    fntbl_entry (on_malloc (an_object e)) (memory_body (array_rt e) ObjectDomain MallocOp) -∗
    fntbl_entry (re_free r) (memory_body (array_rt e) ObjectDomain FreeOp) -∗
    fixed_allocator No (array_rt e) ObjectDomain tobj -∗
    array_grant_callback token tobj -∗ free_callback token ObjectDomain tobj -∗
    fntbl_entry (an_malloc e) (memory_body (array_rt e) MemDomain MallocOp) -∗
    fntbl_entry (ad_mem d) (memory_body (array_rt e) MemDomain FreeOp) -∗
    fixed_allocator Nm (array_rt e) MemDomain tm -∗
    malloc_callback token MemDomain tm -∗ free_callback token MemDomain tm -∗
    array_calls e api r d.
  Proof.
    iIntros "Hfn Hset Hcopy Hnew Hrelease Hobj Hobjfree #Hto Hgrant Hfo
      Hmem Hmemfree #Htm Hcm Hfm".
    iPoseProof (dispatch_array_grant with "Hobj Hto Hgrant") as "Hgrant".
    iPoseProof (wp_malloc_api with "Hmem Htm Hcm") as "Hmem".
    iPoseProof (wp_free_api with "Hmemfree Htm Hfm") as "Hmemfree".
    iPoseProof (wp_free_api with "Hobjfree Hto Hfo") as "Hobjfree".
    by iFrame.
  Qed.
End Dispatch.
