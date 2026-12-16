From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import Payload Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeRecord
  UnicodeAllocation UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeJoinFrame
  UnicodeMaximum UnicodeJoinProbe UnicodeJoinCopy
  UnicodeJoinAllocate UnicodeJoinSource UnicodeJoinText UnicodeCopyFrame UnicodeCopyViews
  UnicodeResizeGuard UnicodeResizeCopy UnicodeResizePrefix UnicodeResizeWrite.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition ur_output new refs w x s n r :=
    (ur_prefix token new r (ui_class x) n (take n s) ∗
      low_count (nu_type new) (incremented refs) ∗ heap w None)%I.

  (* The reader determines which permissions survive the copy.
     Both a borrowed header and an owned indirect buffer can use
     the same allocator, recovery and result protocol. *)
  Definition ur_copy_source u new p x s n (P : iProp Σ) :=
    (uj_value P (call_ptr (uj_max u) p) u32 (class_limit (ui_class x)) ∗
      reads_size P (call_ptr (uj_length u) p) (ui_length x) ∗
      ∀ r (R : iProp Σ), ⌜Z.of_nat n ≤ allocation_limit (ui_class x)⌝ -∗
        P -∗ new_owner token new r (ui_class x) (Z.of_nat n) -∗
        (P -∗ ur_prefix token new r (ui_class x) n (take n s) -∗ R) -∗
        uj_copy_at u r 0 p (Nat.min n (ui_count x)) R)%I.

  Theorem wp_resize_copy_from api u p x s nv n new h N runtime tbl refs w (P : iProp Σ) :
    val_to_Z nv i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    runtime_global h = reserve_runtime d ->
    fntbl_entry api (ur_copy_body u) -∗ ur_copy_source u new p x s n P -∗ P -∗
    new_services token new h (uj_new u) N runtime tbl -∗ low_count (nu_type new) refs -∗
    recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_index api p nv {{ v, P ∗
      unicode_space (failure w ∗ low_count (nu_type new) refs) (ur_output new refs w x s n) v }}.
  Proof.
    iIntros (Hnv Hn Hrt) "Hfn (Hlimit & Hlen & Hcopy) Hsource Hsvc Hcount Hentries Hheap".
    iPoseProof (uj_allocate_reserved token oom gc d t interp cls mt new h _ N runtime tbl
      _ (ui_class x) _ _ Hn Hrt with "Hsvc Hcount Hentries Hheap") as "Hmake".
    iApply (wp_resize_copy _ _ _ _ _ _ Hnv with "Hfn").
    iExists P, (ui_class x), (uj_failure oom gc d t interp cls mt new refs w),
      (uj_created token oom gc d t interp cls mt new refs w (Z.of_nat n) (ui_class x)). iFrame "Hlimit Hsource Hmake".
    iSplit.
    - iIntros "Hsource Hfail". iFrame "Hsource". iLeft. iFrame. by iPureIntro; apply val_to_of_loc.
    - iIntros (r Hnz) "Hsource (%Hfit & Howner & Hcount & Hheap)".
      iExists (ui_count x), P. iFrame "Hsource Hlen".
      iIntros "Hsource". iApply ("Hcopy" with "[] Hsource Howner"); first done. iIntros "Hsource Hprefix".
      iFrame "Hsource". iRight. iExists r. iSplit; first done.
      iAssert (loc_in_bounds r 0) with "[Hprefix]" as "#Hb".
      { iDestruct "Hprefix" as "(_ & _ & [#Hb _] & _)".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iSplitR; last by iFrame.
      iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia.
  Qed.

  Theorem wp_resize_copy_reserved api u p x s nv n new h N runtime tbl ascii e links refs w :
    val_to_Z nv i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    uj_text x s -> runtime_global h = reserve_runtime d ->
    fntbl_entry api (ur_copy_body u) -∗ uj_read_api u ascii (cc_kind e) -∗ uj_source p x -∗
    cc_entries (uj_copy u) e links x (ui_class x) -∗
    new_services token new h (uj_new u) N runtime tbl -∗ low_count (nu_type new) refs -∗
    recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_index api p nv {{ v, uj_source p x ∗
      unicode_space (failure w ∗ low_count (nu_type new) refs) (ur_output new refs w x s n) v }}.
  Proof.
    iIntros (Hnv Hn Htext Hrt) "Hfn #Hread Hsource Hcopy Hsvc Hcount Hentries Hheap".
    iApply (wp_resize_copy_from api u p x s nv n new h N runtime tbl refs w (uj_source p x)
      Hnv Hn Hrt with "Hfn [Hcopy] Hsource Hsvc Hcount Hentries Hheap").
    iSplit; first by iApply (uj_source_limit with "Hread").
    iSplit.
    - iDestruct "Hread" as "[Hlen _]". by iApply uj_source_length.
    - iIntros (r R Hfit) "Hsource Howner Hnext".
      by iApply (wp_ur_write token _ _ _ _ _ _ _ _ _ _ Htext Hfit
        with "Hcopy Hsource Howner Hnext").
  Qed.
End Reserve.
