From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary Memory.
From SnakeEyes.CPython Require Import Thread NoMemoryCode NoMemoryGuard NoMemoryApi
  GCTrackFrame ReserveState ReservePool ReserveHeap MemoryTable MemoryFrame MemoryApi MemoryGC
  SizeDispatch SequenceCheck Increment CountWord ListTake ListAppend ListResizeFrame
  ListRollback ListGrow ListSlots ListAllocated.

Local Open Scope Z_scope.

Section Services.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation pool := (reserve_heap o c d t interp cls mt).
  Local Notation raised := (recovered o c d t interp cls mt).

  (* Both subsystems use the same _PyRuntime. CPython's Mem-domain
     wrapper reads the installed callback. The exception reporter pops a
     preallocated instance or borrows the interpreter's emergency object. *)
  Definition list_services e : iProp Σ :=
    (∃ helper xdec dec inc init N tbl,
      fntbl_entry (resize_error e) (impl_PyErr_NoMemory helper (get_thread c)) ∗
      reporter o helper xdec dec ∗ reserve_code o c d inc init ∗
      fntbl_entry (resize_realloc e) (memory_body (reserve_runtime d) MemDomain ReallocOp) ∗
      fixed_allocator N (reserve_runtime d) MemDomain tbl ∗
      realloc_callback (aligned_ticket token) MemDomain tbl)%I.

  Lemma list_services_ready e w :
    list_services e -∗ pool w None -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) ∗
    (resize_report e (raised w) ∧ pool w None).
  Proof.
    iIntros "Hservices Hw".
    iDestruct "Hservices" as (helper xdec dec inc init N tbl)
      "(Hapi & Hreport & #Hcode & Hmem & Htable & Hcallback)".
    iSplitL "Hmem Htable Hcallback".
    - by iApply (wp_realloc_api with "Hmem Htable Hcallback").
    - iSplit; last done.
      iPoseProof "Hcode" as "[(_ & _ & _ & #Hget) _]".
      iPoseProof (wp__PyThreadState_GET pool with "Hget []") as "#Hthread".
      { iApply reserve_thread_access. }
      iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
      iPoseProof (wp_report_reserve with "Hreport Hcode Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). by iIntros (r) "[_ $]".
  Qed.

  Theorem wp_PyList_Append_reserved env e api p tp flags q k base xs n cap w :
    feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 -> 0 < n+1 ≤ max_int i64 ->
    n = Z.of_nat (length xs) ->
    append_entries env api -∗ grow_entries env e -∗ rollback_entries e k -∗
    list_services e -∗ pool w None -∗
    object_type p tp -∗ type_flags tp flags -∗ low_count q k -∗ upper_half q -∗
    list_header p base n cap -∗ list_slots token base xs cap -∗
    WP call_pair api p q {{ append_allocated_post token p tp flags q k base xs n cap
      (raised w) (pool w None) }}.
  Proof.
    iIntros (Hflag Hk Hx Hn) "Hentries Hgrow Hrollback Hservices Hw Hp Hflags Hlo Hhi Hheader Hslots".
    iDestruct (list_services_ready with "Hservices Hw") as "[Hmem Hcase]".
    by iApply (wp_PyList_Append_allocated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hflag Hk Hx Hn
      with "Hentries Hgrow Hrollback Hmem Hp Hflags Hlo Hhi Hheader Hslots Hcase").
  Qed.
End Services.
