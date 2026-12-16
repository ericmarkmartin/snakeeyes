From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeEmpty UnicodeClass
  UnicodeNewFrame UnicodeNewRequest UnicodeNew UnicodeAllocator UnicodeNewStorage Increment GCHeader GCTrackFrame
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitGraph InitReserve.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.

  Lemma wp_new_empty e api rt v u m :
    val_to_Z v i64 = Some 0 -> val_to_Z u u32 = Some m ->
    fntbl_entry api (new_body e) -∗
    fntbl_entry (nu_empty e) (impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗
    WP Call (Val api) [Val v; Val u] {{ r, ⌜r = val_of_loc (empty_unicode rt)⌝ }}.
  Proof.
    iIntros (Hv Hu) "Hfn Hempty Hrt".
    iApply (wp_PyUnicode_New _ _ _ _ _ _ _ Hv Hu with "Hfn").
    by iApply (wp_unicode_get_empty with "Hempty Hrt").
  Qed.

  Variable oom : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom c d t interp cls mt).
  Local Notation failure := (recovered oom c d t interp cls mt).

  (* Supply the alternative paths with one instance of the reserve.
     On a successful allocation the borrowed tracer field goes back.
     Otherwise the generated PyErr_NoMemory consumes the reserve. *)
  Theorem new_reserve_paths e h w :
    runtime_global h = reserve_runtime d ->
    recovery_entries oom c d (nu_nomemory e) -∗ heap w None -∗
    new_paths e h (failure w) (heap w None).
  Proof.
    iIntros (Hrt) "Hrecover Hheap". rewrite /new_paths Hrt. iSplit.
    - iPoseProof (wp_PyErr_NoMemory_reserve with "Hrecover Hheap") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[-> $]". by iPureIntro; apply val_to_of_loc.
    - by iApply (reserve_tracer with "Hheap").
  Qed.

  Theorem wp_new_from_reserve token e h api N rt tbl v u n m refs w :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    0 < n -> m ≤ 1114111 -> runtime_global h = reserve_runtime d ->
    new_services token e h api N rt tbl -∗ low_count (nu_type e) refs -∗
    recovery_entries oom c d (nu_nomemory e) -∗ heap w None -∗
    WP Call (Val api) [Val v; Val u] {{
      new_result token e refs (storage_for m) n (failure w) (heap w None) }}.
  Proof.
    iIntros (Hv Hu Hn Hm Hrt) "[Hentries Hdispatch] Htype Hrecover Hheap".
    iPoseProof (dispatch_unicode_malloc with "Hdispatch") as "Hmalloc".
    iApply (wp_new_allocated _ _ _ _ _ _ _ _ _ _ _ Hv Hu Hn Hm with "Hentries Hmalloc Htype").
    by iApply (new_reserve_paths with "Hrecover Hheap").
  Qed.

  (* The overflow path does not even need an allocation callback. *)
  Theorem wp_new_overflow_reserved e api v u n m w :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m -> 0 < n -> m ≤ 1114111 ->
    max_int i64 < allocation_size (storage_for m) n ->
    fntbl_entry api (new_body e) -∗
    recovery_entries oom c d (nu_nomemory e) -∗ heap w None -∗
    WP Call (Val api) [Val v; Val u] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ failure w }}.
  Proof.
    iIntros (Hv Hu Hn Hm Hbig) "Hfn Hrecover Hheap".
    iApply (wp_PyUnicode_New _ _ _ _ _ _ _ Hv Hu with "Hfn").
    rewrite /new_route /new_request decide_False; last lia.
    rewrite decide_False; last lia. rewrite /new_attempt decide_False; last lia.
    rewrite decide_True; last by have := allocation_limit_exact (storage_for m) n; lia.
    by iApply (wp_PyErr_NoMemory_reserve with "Hrecover Hheap").
  Qed.
End Reserve.
