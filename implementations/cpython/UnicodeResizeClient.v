From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeRecord
  UnicodeAllocation UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeJoinFrame
  UnicodeJoinAllocate UnicodeJoinSource UnicodeJoinText UnicodeCopyFrame UnicodeCopyViews
  ReserveCells SizeDispatch SequenceCheck Payload SharedCount UnicodeModifiable
  UnicodeResizeGuard UnicodeResizeValid UnicodeResizeShared UnicodeResizeReserve.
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

  (* One spare reference is sufficient. Even if the receiver has
     a subtype header, uniqueness fails before any exact-type test. *)
  Theorem wp_client_resize_reserved client api env pv p x s nv n typ flags count mo dealloc
      new h N runtime tbl ascii e links refs w :
    val_to_Z nv i64 = Some (Z.of_nat n) -> feature flags (1 ≪ 28) = true ->
    0 < Z.of_nat n -> ui_length x ≠ Z.of_nat n -> 1 < count ->
    uj_text x s -> runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api env -∗
    fntbl_entry (ur_worker env) (ur_worker_body env) -∗
    unique_entries mo (ur_modifiable env) -∗ decrement_code (ur_dec env) dealloc -∗
    pointer_word pv p -∗ object_type p typ -∗ type_flags typ flags -∗
    uj_source p x -∗ count_words p count -∗
    fntbl_entry (ur_copy env) (ur_copy_body (ur_common env)) -∗
    uj_read_api (ur_common env) ascii (cc_kind e) -∗
    cc_entries (uj_copy (ur_common env)) e links x (ui_class x) -∗
    new_services token new h (uj_new (ur_common env)) N runtime tbl -∗
    low_count (nu_type new) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_index client pv nv {{ ur_shared_result pv p count
      (object_type p typ ∗ type_flags typ flags ∗ uj_source p x ∗
       failure w ∗ low_count (nu_type new) refs)
      (λ r, object_type p typ ∗ type_flags typ flags ∗ uj_source p x ∗
        ur_output token oom gc d t interp cls mt new refs w x s n r) }}.
  Proof.
    iIntros (Hv Hflags Hn Hdiff Hcount Htext Hrt)
      "Hclient Hcode Hworker Hunique Hdec Hslot Hp Hflags Hsource Hcount Hfn #Hread Hcopy Hsvc Hty Hentries Hheap".
    iPoseProof "Hread" as "[#Hlen _]".
    iDestruct "Hsource" as "(%Hshape & Hold & Hrest)".
    iApply (wp_client_resize_shared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hflags Hn Hdiff Hcount
      with "Hclient [$Hcode $Hworker $Hlen] Hunique Hdec Hslot Hp Hflags Hold Hcount").
    iIntros "Hp Hflags Hold" (v Hval).
    iPoseProof (wp_resize_copy_reserved token oom gc d t interp cls mt _ _ p x s v n _ _ _ _ _ _ _ _ _ _
      Hval Hn Htext Hrt with "Hfn Hread [$Hold $Hrest] Hcopy Hsvc Hty Hentries Hheap") as "Hcopy";
      first done.
    iApply (wp_wand with "Hcopy"). iIntros (z) "[Hsource [[Hnull Hfailed]|Hok]]".
    - iLeft. by iFrame.
    - iDestruct "Hok" as (r Hr) "[Hpre Hr]". iRight. iExists r. by iFrame.
  Qed.
End Client.
