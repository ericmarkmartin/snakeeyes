From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCReference GCTrackFrame
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve TupleReserve
  BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory BytesReallocFrame
  BytesReallocUnpack BytesReallocUnique BytesRealloc BytesReallocBinding.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable thread interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool thread interp cls mt).
  Local Notation recovery := (recovered env c pool thread interp cls mt).

  Lemma br_reserve_paths e w :
    bn_runtime (br_new e) = reserve_runtime pool ->
    recovery_entries env c pool (bn_oom (br_new e)) -∗ heap w None -∗
    tracer_disabled (bn_runtime (br_new e)) ∗ br_paths e (recovery w) (heap w None).
  Proof.
    iIntros (Hrt) "Hoom Hheap". iDestruct (lend_tracer with "Hheap") as "[Ht Hback]".
    rewrite /br_paths Hrt. iFrame "Ht". iSplit; last done. iIntros "Ht".
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom (Hback Ht)") as "Hcall".
    iApply (wp_wand with "Hcall"). by iIntros (v) "[_ $]".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_reserved e pv xs n w (r : val) :=
    ((⌜r = i2v (-1) i32⌝ ∗ pointer_word pv NULL_loc ∗ recovery w) ∨
     (⌜r = i2v 0 i32 ∧ Z.of_nat (bytes_extent n) ≤ max_int i64⌝ ∗
       ∃ q, pointer_word pv q ∗ bytes_record token (br_new e) q n ∗
         br_payload q (take n xs) n ∗ heap w None))%I.

  Theorem wp_br_reserved e api get_size N tbl pv iv n p flags xs w :
    bn_runtime (br_new e) = reserve_runtime pool ->
    val_to_Z iv i64 = Some (Z.of_nat n) -> bytes_flag flags = true ->
    (0 < n)%nat -> xs ≠ [] -> length xs ≠ n ->
    br_bound token e api get_size N tbl -∗ bytes_bounds token n -∗
    recovery_entries env c pool (bn_oom (br_new e)) -∗
    pointer_word pv p -∗ bytes_record token (br_new e) p (length xs) -∗ (p +ₗ 32) ↦ xs -∗
    type_flags (bn_type (br_new e)) flags -∗ heap w None -∗
    WP call_index api pv iv {{ r, type_flags (bn_type (br_new e)) flags ∗
      br_reserved e pv xs n w r }}.
  Proof.
    iIntros (Hrt Hi Htype Hn Hxs Hne) "Hcode Hbounds Hoom Hp Hrecord Hxs Hflags Hheap".
    iPoseProof (br_bind with "Hcode") as "Hservices".
    iDestruct (br_reserve_paths _ _ Hrt with "Hoom Hheap") as "[Htrace Hpaths]".
    iPoseProof (br_take_record with "Hrecord Hxs") as "Hold".
    iPoseProof (wp__PyBytes_Resize_unique _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Htype Hn Hxs Hne
      with "Hservices Hbounds Hp Hold Hflags Htrace Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[$ [[Hr Hfail]|Hsuccess]]".
    - iLeft. iDestruct "Hfail" as "[Hp Herr]". iFrame. by iApply (br_null_exact with "Hp").
    - by iRight.
  Qed.
End Reserve.
