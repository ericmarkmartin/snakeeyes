From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeRecord
  UnicodeAllocation UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeJoinFrame
  UnicodeJoinAllocate UnicodeJoinSource UnicodeJoinText UnicodeCopyFrame UnicodeCopyViews
  ReserveCells SizeDispatch SequenceCheck Payload SharedCount UnicodeModifiable
  IntegerCell Immortal ObjectDropType ObjectRelease LastDispatch
  UnicodeResizeGuard UnicodeResizeValid UnicodeResizeReserve UnicodeResizePrefix
  UnicodeSubtypeSource UnicodeSubtypeCheck UnicodeSubtypeReserve UnicodeSubtypeClient.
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
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition us_zero p typ c s data hash :=
    (full_count p 0 1 ∗ type_word p typ ∗ integer_field (p +ₗ 24) i64 hash ∗
      us_text p c s data)%I.

  Definition us_result m pv p typ flags baseflags c s data hash drop refs w (P Q : iProp Σ) v :=
    (⌜v = i2v (-1) i32⌝ ∗ pointer_word pv p ∗ us_private p typ c s data hash ∗
       us_types m typ flags baseflags ∗ destructor_slot typ (re_slot drop) ∗
       low_count (mo_base m) refs ∗ failure w ∗ P ∨
     ⌜v = i2v 0 i32⌝ ∗ Q)%I.

  (* The copy path allocates an exact base string. Only after the
     slot names that new allocation does CPython decrement the old
     count and call tp_dealloc. All remaining subtype fields can
     travel in P, including a cached encoding and allocation tokens. *)
  Theorem wp_client_resize_subtype client api env pv p typ flags baseflags c s data hash nv n m
      new h N runtime tbl ascii e links refs w drop (P Q : iProp Σ) :
    val_to_Z nv i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n -> character_count s ≠ Z.of_nat n ->
    feature flags (1 ≪ 28) = true -> typ.2 ≠ (mo_base m).2 ->
    nu_type new = mo_base m -> runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api env -∗
    fntbl_entry (ur_worker env) (ur_worker_body env) -∗
    modify_entries m (ur_modifiable env) -∗
    pointer_word pv p -∗ us_private p typ c s data hash -∗ us_types m typ flags baseflags -∗
    fntbl_entry (ur_copy env) (ur_copy_body (ur_common env)) -∗
    uj_read_api (ur_common env) ascii (cc_kind e) -∗
    cc_entries (uj_copy (ur_common env)) e links (us_input c s data) c -∗
    new_services token new h (uj_new (ur_common env)) N runtime tbl -∗
    low_count (mo_base m) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    last_dispatch (ur_dec env) (reserve_runtime d) drop -∗ destructor_slot typ (re_slot drop) -∗ P -∗
    (∀ r, ⌜r ≠ NULL_loc⌝ -∗ pointer_word pv r -∗ ur_prefix token new r c n (take n s) -∗
      low_count (mo_base m) (incremented refs) -∗ heap w None -∗
      us_zero p typ c s data hash -∗ us_types m typ flags baseflags -∗
      destructor_slot typ (re_slot drop) -∗ P -∗ WP call_ptr (re_slot drop) p {{ _, Q }}) -∗
    WP call_index client pv nv {{ us_result m pv p typ flags baseflags c s data hash drop refs w P Q }}.
  Proof.
    iIntros (Hv Hn Hdiff Hflags Hty Hbase Hrt)
      "Hclient Hcode Hworker Hmod Hslot Hsource Htypes Hfn #Hread Hcopy Hsvc Hcount Hentries
        Hheap Hrelease Hd HP Hnext".
    iPoseProof "Hread" as "[#Hlen _]".
    iApply (wp_client_resize_subtype_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (failure w ∗ low_count (nu_type new) refs)%I
      (ur_output token oom gc d t interp cls mt new refs w (us_input c s data) s n) _
      Hv Hn Hdiff Hflags Hty with "Hclient [$Hcode $Hworker $Hlen] Hmod Hslot Hsource Htypes
        [Hfn Hcopy Hsvc Hcount Hentries Hheap]").
    { iIntros (z Hz) "Htext". iEval (rewrite -Hbase) in "Hcount".
      by iApply (wp_resize_copy_subtype token oom gc d t interp cls mt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hz Hn Hrt with "Hfn Hread Htext Hcopy Hsvc Hcount Hentries Hheap"). }
    iSplit.
    - iIntros "Hslot Hsource Htypes [Hfailure Hcount]". iEval (rewrite Hbase) in "Hcount".
      iLeft. by iFrame.
    - iIntros (r Hnz) "Hslot (Hlo & Hhi & Htype & Hhash & Htext) Htypes (Hprefix & Hcount & Hheap)".
      iEval (rewrite Hbase) in "Hcount".
      iDestruct (reserve_tracer with "Hheap") as "[Htrace Hclose]".
      iApply (wp_last_dispatch _ _ _ _ _ None with "Hrelease Htrace Hd Htype Hlo Hhi").
      iIntros "Htrace Hd Htype Hzero".
      iApply (wp_wand with "(Hnext [] Hslot Hprefix Hcount (Hclose Htrace)
        [$Hzero $Htype $Hhash $Htext] Htypes Hd HP)"); first done.
      iIntros (v) "HQ". iRight. by iFrame.
  Qed.
End Client.
