From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text Codecs.
From SnakeEyes.CAPI Require Import Memory Codecs.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryApi MemCopyModel
  ObjectNewBody ObjectNew ByteArrayNewFrame ByteArrayNewFinish ByteArrayNewCopy ByteArrayNew
  ByteArrayNewHeader ByteArrayNewApi.
From SnakeEyes.Examples.Codecs Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem wp_client_sized_array e client api Nm tm No tobj :
    fntbl_entry client (impl_client_sized_array api) -∗
    fntbl_entry api (array_new_body e) -∗ array_set_size e -∗
    fntbl_entry (an_copy e) memcpy_body -∗
    fixed_new_entries (an_object e) (an_new e) -∗
    fntbl_entry (on_malloc (an_object e)) (memory_body (array_rt e) ObjectDomain MallocOp) -∗
    fixed_allocator No (array_rt e) ObjectDomain tobj -∗
    malloc_callback (aligned_ticket token) ObjectDomain tobj -∗
    fntbl_entry (an_malloc e) (memory_body (array_rt e) MemDomain MallocOp) -∗
    fixed_allocator Nm (array_rt e) MemDomain tm -∗
    malloc_callback token MemDomain tm -∗
    array_registry token model runtime owned e -∗
    sized_input_spec model runtime owned (CopyBytes ByteArray) client.
  Proof.
    iIntros "Hclient Hfn Hset Hcopy Hnew Hobj Hto Hco Hmem Htm Hcm Hregistry".
    iPoseProof (wp_malloc_api with "Hobj Hto Hco") as "Hobj".
    iPoseProof (wp_malloc_api with "Hmem Htm Hcm") as "Hmem".
    iApply (wp_sized _ _ _ AsArray with "Hclient").
    iApply (wp_array_copy_api with "[Hfn Hset Hcopy Hmem] [$Hnew $Hobj] Hregistry").
    iIntros (bs). rewrite /array_constructor /array_copy_entry. by iFrame.
  Qed.
End Client.
