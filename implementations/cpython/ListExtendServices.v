From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed Construction SequenceStorage.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import Thread NoMemoryCode NoMemoryGuard NoMemoryApi
  GCTrackFrame ReserveState ReservePool ReserveHeap MemoryTable MemoryFrame MemoryApi MemoryGC
  ListResizeFrame ListRepeatSlot ListRepeatReserve ListDeleteRelease ListConcatCode
  ListExtend SequenceFast ListFast ListExtendCode ListExtendFrame ListExtendSource
  ListExtendCounts ListExtendMemory ListExtendStorage ListExtendPath.

Section Services.
  Context `{Countable Id, !refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).

  (* Allocation and resize consult the same installed Mem-domain table.
     The failure branch uses PyErr_NoMemory and the interpreter reserve. *)
  Definition extension_services path :=
    let r := el_resize path in let rt := reserve_runtime d in
    (∃ helper xdec dec inc init N tbl,
       fntbl_entry (resize_error r) (impl_PyErr_NoMemory helper (get_thread g)) ∗
       reporter o helper xdec dec ∗ reserve_code o g d inc init ∗
       fntbl_entry (el_malloc path) (memory_body rt MemDomain MallocOp) ∗
       fntbl_entry (resize_realloc r) (memory_body rt MemDomain ReallocOp) ∗
       fixed_allocator N rt MemDomain tbl ∗
       malloc_callback (aligned_ticket token) MemDomain tbl ∗
       realloc_callback (aligned_ticket token) MemDomain tbl)%I.

  Lemma extension_services_ready path l :
    resize_error (el_resize path) = rl_oom l ->
    (∀ w pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    extension_services path -∗
    malloc_api (aligned_ticket token) MemDomain (el_malloc path) ∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc (el_resize path)) ∗
    repeat_exhausted effects reserve l.
  Proof.
    iIntros (Herr Herror) "Hservice".
    iDestruct "Hservice" as (helper xdec dec inc init N tbl)
      "(Hoom & Hreport & Hcode & Hmalloc & Hrealloc & #Htable & Hallocate & Hresize)".
    iSplitL "Hmalloc Hallocate"; first by iApply (wp_malloc_api with "Hmalloc Htable Hallocate").
    iSplitL "Hrealloc Hresize"; first by iApply (wp_realloc_api with "Hrealloc Htable Hresize").
    iEval (rewrite Herr) in "Hoom".
    by iApply (repeat_from_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ Herror
      with "Hoom Hreport Hcode").
  Qed.

  Theorem extend_from_services path ext l api is_list :
    let f := el_acquire path in let e := el_loop path in let r := el_resize path in
    ex_list ext = sf_list f -> ex_tuple ext = sf_tuple f ->
    resize_error r = rl_oom l -> xe_resize e = resize_api r ->
    (∀ w pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    fntbl_entry api (extend_body ext l) -∗
    fntbl_entry (ex_type ext) (impl_Py_IS_TYPE (sf_type f)) -∗
    fntbl_entry (ex_fast ext) (impl_list_extend_lock_held (el_message path)
      (el_fast path) (el_drop path) (el_copy path)) -∗
    fast_entries f (el_fast path) -∗ fast_retain f -∗ guarded_decrement (el_drop path) -∗
    fntbl_entry (el_copy path) (extension_body e) -∗ extension_readers e is_list -∗
    fntbl_entry (xe_set e) impl_Py_SET_SIZE -∗
    fntbl_entry (xe_pre e) (impl_list_preallocate_exact (resize_error r) (el_malloc path)) -∗
    resize_entries (el_append path) r -∗ extension_retain e -∗
    extension_services path -∗ extend_entries token reserve effects path ext l api is_list.
  Proof.
    iIntros (f e r Hl Ht Herr Hr Herror) "Hapi Htest Hlocked Hfast Hnew Hdrop Hloop Hreads
      Hset Hpre Hresize Hretain Hservice".
    iDestruct (extension_services_ready path l Herr Herror with "Hservice") as
      "(Hmalloc & Hrealloc & Hoom)".
    rewrite /extend_entries /locked_entries /extension_config /extension_allocators.
    by iFrame.
  Qed.
End Services.
