From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory ObjectInit.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Memory ObjectInit.
From SnakeEyes.Examples.ObjectInit Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts GCHeader GCTrackFrame
  NoMemoryGuard ReserveState MemoryTable MemoryFrame MemoryApi MemoryGC
  RawMemoryCode RawMemoryBlock RawMemoryApi RawMemoryGC
  InitCode InitFrame InitVar InitApi InitGraph InitReserve.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation m := (instance_model profile interp).
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).
  Local Notation receiver := (counted_receiver γ (λ p : loc, p)).
  Local Notation fresh := (instance_owner γ token).
  Local Notation recovery := (recovery_entries e c d).

  Theorem wp_init_client a client api :
    runtime_global (header_code a) = reserve_runtime d ->
    fntbl_entry client (impl_client_init api) -∗
    fntbl_entry api (init_body a None) -∗ init_entries a None -∗
    recovery (report_oom a) -∗
    init_api m runtime receiver fresh (aligned_ticket token) client.
  Proof.
    iIntros (Hrt) "Hclient Hapi Hinit Hoom". iApply (wp_init with "Hclient").
    by iApply (wp_init_reserved with "Hapi Hinit Hoom").
  Qed.

  Theorem wp_init_var_client a client api :
    runtime_global (header_code a) = reserve_runtime d ->
    fntbl_entry client (impl_client_init_var api) -∗
    fntbl_entry api (impl_PyObject_InitVar (report_oom a) (init_variable a)) -∗
    variable_entries a -∗ recovery (report_oom a) -∗
    init_var_api m runtime receiver fresh (aligned_ticket token) client.
  Proof.
    iIntros (Hrt) "Hclient Hapi Hinit Hoom". iApply (wp_init_var with "Hclient").
    by iApply (wp_init_var_reserved with "Hapi Hinit Hoom").
  Qed.

  Theorem wp_allocate_fixed_reserved a client api malloc h cls w :
    runtime_global (header_code a) = reserve_runtime d ->
    profile cls = Some empty_layout -> is_class (live_objects w) cls ->
    fntbl_entry client (impl_client_allocate_fixed api malloc) -∗
    malloc_api (aligned_ticket token) ObjectDomain malloc -∗
    fntbl_entry api (init_body a None) -∗ init_entries a None -∗
    recovery (report_oom a) -∗ receiver h cls -∗ runtime w None -∗
    WP call_ptr client h {{ empty_result m runtime receiver fresh h cls w }}.
  Proof.
    iIntros (Hrt Hl Hclass) "Hclient Hmalloc Hapi Hinit Hoom Hcls Hw".
    iApply (wp_allocate_fixed with "Hclient Hmalloc [Hapi Hinit Hoom] Hcls Hw"); [done|done|].
    by iApply (wp_init_reserved with "Hapi Hinit Hoom").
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
  Variable t interp error_class mt : loc.
  Local Notation m := (instance_model profile interp).
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).
  Local Notation receiver := (counted_receiver γ (λ p : loc, p)).
  Local Notation fresh := (instance_owner γ (raw_ticket token)).

  (* The client unconditionally passes the allocation result into
     PyObject_Init. The only allocator specification is libc malloc. *)
  Theorem wp_allocate_fixed_raw a client api malloc h cls w N tbl libc :
    runtime_global (header_code a) = reserve_runtime d ->
    profile cls = Some empty_layout -> is_class (live_objects w) cls ->
    fntbl_entry client (impl_client_allocate_fixed api malloc) -∗
    fntbl_entry malloc (memory_body (reserve_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (reserve_runtime d) ObjectDomain tbl -∗
    fntbl_entry (mem_malloc tbl) (impl__PyMem_RawMalloc libc) -∗
    libc_malloc (aligned_ticket token) ObjectDomain libc -∗
    fntbl_entry api (init_body a None) -∗ init_entries a None -∗
    recovery_entries e c d (report_oom a) -∗ receiver h cls -∗ runtime w None -∗
    WP call_ptr client h {{ empty_result m runtime receiver fresh h cls w }}.
  Proof.
    iIntros (Hrt Hl Hclass) "Hclient Hmalloc Htable Hraw Hlibc Hapi Hinit Hoom Hcls Hw".
    iApply (wp_allocate_fixed_reserved with
      "Hclient [Hmalloc Htable Hraw Hlibc] Hapi Hinit Hoom Hcls Hw"); [done|done|done|].
    iApply (wp_malloc_api with "Hmalloc Htable").
    by iApply (wp_aligned_callback with "Hraw Hlibc").
  Qed.
End Raw.
