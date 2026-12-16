From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitGraph InitReserve ReserveCells SequenceCheck UnicodeClass UnicodeNewFrame
  UnicodeModifiable UnicodeResizeGuard UnicodeMoveFrame UnicodeMovePrivate UnicodeMoveWorker
  UnicodeMoveReserve UnicodeWarmFields UnicodeWarmFlush UnicodeWarmWorker.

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

  Definition uw_result pv p new c s k bytes n w (v : val) :=
    (if bool_decide (Z.of_nat n > allocation_limit c) then
       ⌜v = i2v (-1) i32⌝ ∗ pointer_word pv p ∗ uw_text token new p c s k bytes ∗ failure w
     else um_result token oom gc d t interp cls mt pv p new c s n w v)%I.

  Lemma wp_unicode_resize_warm_reserved e helper links m pv p new c s k bytes n flags v w :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    character_count s ≠ Z.of_nat n -> nu_type new = mo_base m ->
    um_runtime e = reserve_runtime d ->
    um_worker_entries e m -∗ um_services token e helper links c -∗ uw_flush token e -∗
    pointer_word pv p -∗ uw_text token new p c s k bytes -∗ type_flags (nu_type new) flags -∗
    recovery_entries oom gc d (um_error e) -∗ heap w None -∗
    WP call_index (ur_worker (um_resize e)) pv v {{ r,
      type_flags (nu_type new) flags ∗ uw_result pv p new c s k bytes n w r }}.
  Proof.
    iIntros (Hv Hn Hdiff Hty Hrt)
      "Hworker Hsvc Hfree Hslot Hobject Hflags Hrecover Hheap".
    iDestruct (reserve_tracer with "Hheap") as "[Htrace Hclose]".
    iApply (wp_unicode_resize_warm token _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hn Hdiff Hty
      with "Hworker Hsvc Hfree [Htrace] Hslot Hobject Hflags"); first by rewrite Hrt.
    iIntros "Hflags". rewrite /uw_slot /uw_result.
    case_bool_decide.
    - rewrite Hrt. iIntros "Htrace Hslot Hobject".
      iPoseProof (wp_PyErr_NoMemory_reserve with "Hrecover (Hclose Htrace)") as "Herr".
      iApply (wp_wand with "Herr"). iIntros (r) "[_ Hfailure]". by iFrame.
    - rewrite /um_slot Hrt. iSplit.
      + iIntros "Htrace Hslot Hobject".
        iPoseProof (wp_PyErr_NoMemory_reserve with "Hrecover (Hclose Htrace)") as "Herr".
        iApply (wp_wand with "Herr"). iIntros (r) "[_ Hfailure]".
        iFrame "Hflags". iLeft. by iFrame.
      + iIntros (r Hnz) "Htrace Hslot Hprefix". iFrame "Hflags". iRight. iSplit; first done.
        iSplitL "Hclose Htrace"; first by iApply "Hclose".
        iExists r. by iFrame.
  Qed.
End Reserve.
