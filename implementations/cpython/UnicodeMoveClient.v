From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitReserve ReserveCells SequenceCheck GCHeader MemoryTable MemoryFrame MemoryApi
  MemoryGC UnicodeNewFrame UnicodeJoinText UnicodeModifiable UnicodeResizeGuard
  UnicodeResizeEntry UnicodeResizeValid UnicodeMoveFrame UnicodeCacheEmpty UnicodeMoveFields
  UnicodeMoveMemory UnicodeMovePrivate UnicodeMoveLoan UnicodeMoveWorker UnicodeMoveReserve.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition um_bindings e helper links c N tbl :=
    (um_reference e helper ∗ um_store_entries e links c ∗ um_cache_entries e ∗
      fntbl_entry (um_realloc e) (memory_body (um_runtime e) ObjectDomain ReallocOp) ∗
      fixed_allocator N (um_runtime e) ObjectDomain tbl ∗
      realloc_callback (aligned_ticket token) ObjectDomain tbl)%I.

  Lemma um_bind e helper links c N tbl :
    um_bindings e helper links c N tbl -∗ um_services token e helper links c.
  Proof.
    iIntros "($ & $ & $ & Halloc & Htable & Hresize)".
    by iApply (wp_realloc_api with "Halloc Htable Hresize").
  Qed.

  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).

  (* An actual Limited API caller, a private compact operand and a
     positive size change. The reserve is consumed only on failure. *)
  Theorem wp_client_resize_private client api e helper links m pv p new c s n flags v w N tbl :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    character_count s ≠ Z.of_nat n -> nu_type new = mo_base m ->
    feature flags (1 ≪ 28) = true -> um_runtime e = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api (um_resize e) -∗
    um_worker_entries e m -∗ um_bindings e helper links c N tbl -∗
    pointer_word pv p -∗ uj_plain token new p c s -∗ type_flags (nu_type new) flags -∗
    recovery_entries oom gc d (um_error e) -∗ heap w None -∗
    WP call_index client pv v {{ r, type_flags (nu_type new) flags ∗
      um_result token oom gc d t interp cls mt pv p new c s n w r }}.
  Proof.
    iIntros (Hv Hn Hdiff Hty Htext Hrt) "Hclient [Hfn Htype] Hworker Hbind Hslot
      (%Ht & [Hty Hticket] & Hrecord & Hdata) Hflags Hrecover Hheap".
    iApply (wp_forward_index _ _ _ _ _ _ Hv with "Hclient").
    iApply (wp_PyUnicode_Resize _ _ _ _ _ _ Hv with "Hfn").
    iApply (ur_checked_request _ _ _ _ (type_word p (nu_type new) ∗ type_flags (nu_type new) flags)%I
      (feature flags (1 ≪ 28)) with "[Htype] Hslot [$Hty $Hflags]"); first by iApply um_operand.
    iIntros "Hslot [Hty Hflags]". rewrite Htext bool_decide_eq_false_2; last lia.
    iIntros (z Hz). iPoseProof (um_bind with "Hbind") as "Hsvc".
    iApply (wp_unicode_resize_reserved token oom gc d t interp cls mt _ _ _ _ _ _ _ _ _ _ _ _ _
      Hz Hn Hdiff Hty Hrt with "Hworker Hsvc Hslot [$Hty $Hticket $Hrecord $Hdata]
        Hflags Hrecover Hheap"). done.
  Qed.
End Client.
