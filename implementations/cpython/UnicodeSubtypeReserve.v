From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import Payload Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeRecord
  UnicodeAllocation UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeJoinFrame
  UnicodeMaximum UnicodeJoinProbe UnicodeJoinCopy
  UnicodeJoinAllocate UnicodeJoinSource UnicodeJoinText UnicodeCopyFrame UnicodeCopyViews
  UnicodeResizeGuard UnicodeResizeCopy UnicodeResizePrefix UnicodeResizeReserve
  UnicodeSubtypeSource UnicodeSubtypeRead UnicodeSubtypeWrite.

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

  Lemma us_copy_source u new p c s data n ascii e links :
    uj_read_api u ascii (cc_kind e) -∗
    cc_entries (uj_copy u) e links (us_input c s data) c -∗
    ur_copy_source token u new p (us_input c s data) s n (us_text p c s data).
  Proof.
    iIntros "#Hread Hcopy".
    iSplit; first by iApply (us_maximum with "Hread").
    iSplit.
    - iDestruct "Hread" as "[Hlen _]". by iApply us_length.
    - iIntros (r R Hfit) "Hsource Howner Hnext".
      by iApply (wp_us_write token _ _ _ _ _ _ _ _ _ _ _ Hfit
        with "Hcopy Hsource Howner Hnext").
  Qed.

  Theorem wp_resize_copy_subtype api u p c s data nv n new h N runtime tbl ascii e links refs w :
    val_to_Z nv i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    runtime_global h = reserve_runtime d ->
    fntbl_entry api (ur_copy_body u) -∗ uj_read_api u ascii (cc_kind e) -∗
    us_text p c s data -∗ cc_entries (uj_copy u) e links (us_input c s data) c -∗
    new_services token new h (uj_new u) N runtime tbl -∗ low_count (nu_type new) refs -∗
    recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_index api p nv {{ v, us_text p c s data ∗
      unicode_space (failure w ∗ low_count (nu_type new) refs)
        (ur_output token oom gc d t interp cls mt new refs w (us_input c s data) s n) v }}.
  Proof.
    iIntros (Hnv Hn Hrt) "Hfn Hread Hsource Hcopy Hsvc Hcount Hentries Hheap".
    iApply (wp_resize_copy_from token oom gc d t interp cls mt api u p (us_input c s data)
      s nv n new h N runtime tbl refs w (us_text p c s data)
      Hnv Hn Hrt with "Hfn [Hread Hcopy] Hsource Hsvc Hcount Hentries Hheap").
    by iApply (us_copy_source with "Hread Hcopy").
  Qed.
End Reserve.
