From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeRecord
  UnicodeAllocation UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeJoinFrame
  UnicodeJoinAllocate UnicodeJoinSource UnicodeJoinText UnicodeCopyFrame UnicodeCopyViews
  ReserveCells SizeDispatch SequenceCheck Payload ObjectDrop UnicodeModifiable
  IntegerCell Immortal ObjectDropType ObjectRelease LastDispatch
  UnicodeResizeGuard UnicodeResizeValid UnicodeResizeReserve UnicodeResizePrefix
  UnicodeSubtypeSource UnicodeSubtypeCheck UnicodeSubtypeClient UnicodeSubtypeLinked
  UnicodeMoveFrame UnicodeSubtypeStatic.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Definition us_published m pv typ flags baseflags c s n new refs w drop :=
    (us_types m typ flags baseflags ∗ object_slots typ (re_slot drop) (re_free drop) ∗
      low_count (mo_base m) (incremented refs) ∗ heap w None ∗
      ∃ r, ⌜r ≠ NULL_loc⌝ ∗ pointer_word pv r ∗ ur_prefix token new r c n (take n s))%I.

  (* A non-GC direct C subtype with the standard base destructor
     and an exact 64-byte object allocation needs no additional
     finalizer contract. The copy and drop use one allocator table. *)
  Theorem wp_client_resize_direct client api e pv p typ flags baseflags c s data hash nv n m
      new h N obj ascii copy links refs w drop u M mem cache :
    val_to_Z nv i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n -> character_count s ≠ Z.of_nat n ->
    feature flags (1 ≪ 28) = true -> typ.2 ≠ (mo_base m).2 ->
    nu_type new = mo_base m -> runtime_global h = reserve_runtime d ->
    um_runtime e = reserve_runtime d -> um_data e = cc_data copy ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api (um_resize e) -∗
    fntbl_entry (ur_worker (um_resize e)) (ur_worker_body (um_resize e)) -∗
    modify_entries m (ur_modifiable (um_resize e)) -∗
    pointer_word pv p -∗ us_private p typ c s data hash -∗ us_types m typ flags baseflags -∗
    fntbl_entry (ur_copy (um_resize e)) (ur_copy_body (ur_common (um_resize e))) -∗
    uj_read_api (ur_common (um_resize e)) ascii (cc_kind copy) -∗
    cc_entries (uj_copy (ur_common (um_resize e))) copy links (us_input c s data) c -∗
    new_services token new h (uj_new (ur_common (um_resize e))) N (um_runtime e) obj -∗
    low_count (mo_base m) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    us_entries token (ur_dec (um_resize e)) e drop u obj M mem -∗
    object_slots typ (re_slot drop) (re_free drop) -∗ us_owned token p c s data cache -∗
    WP call_index client pv nv {{ us_result oom gc d t interp cls mt m pv p typ flags baseflags
      c s data hash drop refs w
      (free_slot typ (re_free drop) ∗ us_owned token p c s data cache)
      (us_published m pv typ flags baseflags c s n new refs w drop) }}.
  Proof.
    iIntros (Hv Hn Hdiff Hflags Hty Hbase Hrt Hr Hd)
      "Hclient Hcode Hworker Hmod Hslot Hsource Htypes Hfn Hread #Hcopy
        (Hnew & Hmalloc & #Htable & Hcb) Hcount Hentries Hheap Hapi [Hd Hfree] Howned".
    iPoseProof "Hcopy" as "(_ & _ & _ & #Hdata & _)".
    iPoseProof (us_release_api token _ _ _ _ _ _ _ _ links data with "Hapi Htable []")
      as "[Hrelease #Hdirect]"; first by rewrite Hd.
    iEval (rewrite Hr) in "Hrelease".
    iApply (wp_client_resize_subtype token oom gc d t interp cls mt client api (um_resize e)
      pv p typ flags baseflags c s data hash nv n m new h N (um_runtime e) obj ascii copy links
      refs w drop (free_slot typ (re_free drop) ∗ us_owned token p c s data cache)%I
      (us_published m pv typ flags baseflags c s n new refs w drop)
      Hv Hn Hdiff Hflags Hty Hbase Hrt with
      "Hclient Hcode Hworker Hmod Hslot Hsource Htypes Hfn Hread Hcopy
       [$Hnew $Hmalloc $Htable $Hcb] Hcount Hentries Hheap Hrelease Hd [$Hfree $Howned]").
    iIntros (r Hnz) "Hslot Hprefix Hcount Hheap Hzero Htypes Hd [Hfree Howned]".
    iApply (wp_wand with "(Hdirect Hfree Hzero Howned)").
    iIntros (v) "Hfree". iFrame "Htypes Hd Hfree Hcount Hheap".
    iExists r. by iFrame.
  Qed.
End Client.
