From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.Examples.ObjectInit Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts GCHeader GCTrackFrame
  NoMemoryGuard ReserveState MemoryTable MemoryFrame MemoryApi MemoryGC
  RawMemoryCode RawMemoryBlock RawMemoryApi RawMemoryGC
  InitFrame InitApi InitGraph InitReserve GenericCode GenericNew GenericApi
  GenericWorker GenericZero GenericPlain GenericClass GenericReserve.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt slot : loc.
  Local Notation m := (instance_model profile interp).
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).
  Local Notation receiver := (ordinary_class γ profile slot).
  Local Notation fresh := (instance_owner γ token).
  Local Notation own := (counted_owned γ (λ p : loc, p)).

  Definition ordinary_entries a malloc : iProp Σ :=
    (∃ track alloc,
      fntbl_entry slot (impl_PyType_GenericAlloc track alloc (generic_test a)) ∗
      allocation_worker_entries a alloc malloc ∗
      variable_entries (generic_init a) ∗ recovery_entries e c d (report_oom (generic_init a)))%I.

  Theorem wp_ordinary_alloc a malloc :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    ordinary_entries a malloc -∗ malloc_api (aligned_ticket token) ObjectDomain malloc -∗
    zero_block (zero_memory a) -∗ alloc_api m runtime receiver fresh slot.
  Proof.
    iIntros (Hrt) "Hentries Hmalloc Hzero".
    iDestruct "Hentries" as (track alloc) "(Hslot & #Hworker & Hinit & Hoom)".
    iPoseProof "Hworker" as "[_ [(_ & _ & #Htest) _]]".
    iApply (wp_PyType_GenericAlloc with "Hslot Htest").
    by iApply (wp_plain_untracked with "Hworker Hmalloc Hzero Hinit Hoom").
  Qed.

  Theorem wp_ordinary_new a malloc api :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    fntbl_entry api impl_PyType_GenericNew -∗ ordinary_entries a malloc -∗
    malloc_api (aligned_ticket token) ObjectDomain malloc -∗ zero_block (zero_memory a) -∗
    new_api m runtime receiver fresh own api.
  Proof.
    iIntros (Hrt) "Hapi Hentries Hmalloc Hzero".
    iApply (wp_PyType_GenericNew with "Hapi").
    iApply (default_access _ _ _ _ _ slot with "[]"); first iApply ordinary_slot.
    by iApply (wp_ordinary_alloc with "Hentries Hmalloc Hzero").
  Qed.
End Clients.

Section Raw.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt slot : loc.
  Local Notation m := (instance_model profile interp).
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).
  Local Notation receiver := (ordinary_class γ profile slot).
  Local Notation fresh := (instance_owner γ (raw_ticket token)).
  Local Notation own := (counted_owned γ (λ p : loc, p)).

  Definition raw_object_allocator malloc : iProp Σ :=
    (∃ N tbl libc,
      fntbl_entry malloc (memory_body (reserve_runtime d) ObjectDomain MallocOp) ∗
      fixed_allocator N (reserve_runtime d) ObjectDomain tbl ∗
      fntbl_entry (mem_malloc tbl) (impl__PyMem_RawMalloc libc) ∗
      libc_malloc (aligned_ticket token) ObjectDomain libc)%I.

  Lemma raw_object_malloc malloc :
    raw_object_allocator malloc -∗
    malloc_api (aligned_ticket (raw_ticket token)) ObjectDomain malloc.
  Proof.
    iIntros "H". iDestruct "H" as (N tbl libc) "(Hmalloc & Htable & Hraw & Hlibc)".
    iApply (wp_malloc_api with "Hmalloc Htable").
    by iApply (wp_aligned_callback with "Hraw Hlibc").
  Qed.

  Theorem wp_generic_alloc_raw a client malloc :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    fntbl_entry client (impl_client_generic_alloc slot) -∗
    ordinary_entries e c d slot a malloc -∗ raw_object_allocator malloc -∗
    zero_block (zero_memory a) -∗ alloc_api m runtime receiver fresh client.
  Proof.
    iIntros (Hrt) "Hclient Hentries Hmalloc Hzero".
    iApply (wp_generic_alloc with "Hclient").
    iApply (wp_ordinary_alloc with "Hentries [Hmalloc] Hzero"); first done.
    by iApply (raw_object_malloc with "Hmalloc").
  Qed.

  Theorem wp_generic_new_raw a client api malloc :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    fntbl_entry client (impl_client_generic_new api) -∗
    fntbl_entry api impl_PyType_GenericNew -∗ ordinary_entries e c d slot a malloc -∗
    raw_object_allocator malloc -∗ zero_block (zero_memory a) -∗
    new_api m runtime receiver fresh own client.
  Proof.
    iIntros (Hrt) "Hclient Hapi Hentries Hmalloc Hzero".
    iApply (wp_generic_new with "Hclient").
    iApply (wp_ordinary_new with "Hapi Hentries [Hmalloc] Hzero"); first done.
    by iApply (raw_object_malloc with "Hmalloc").
  Qed.
End Raw.
