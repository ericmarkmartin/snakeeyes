From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitGraph InitReserve ReserveCells SequenceCheck UnicodeNewFrame UnicodeJoinText
  UnicodeModifiable UnicodeResizeGuard UnicodeResizePrefix UnicodeMoveFrame UnicodeMoveGuard
  UnicodeMovePrivate UnicodeMoveWorker.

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

  Definition um_result pv p new c s n w (v : val) :=
    ((⌜v = i2v (-1) i32⌝ ∗ pointer_word pv p ∗ uj_plain token new p c s ∗ failure w) ∨
     (⌜v = i2v 0 i32⌝ ∗ heap w None ∗
       ∃ r, ⌜r ≠ NULL_loc⌝ ∗ pointer_word pv r ∗ ur_prefix token new r c n (take n s)))%I.

  Lemma wp_unicode_resize_reserved e helper links m pv p new c s n flags v w :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    character_count s ≠ Z.of_nat n -> nu_type new = mo_base m ->
    um_runtime e = reserve_runtime d ->
    um_worker_entries e m -∗ um_services token e helper links c -∗
    pointer_word pv p -∗ uj_plain token new p c s -∗ type_flags (nu_type new) flags -∗
    recovery_entries oom gc d (um_error e) -∗ heap w None -∗
    WP call_index (ur_worker (um_resize e)) pv v {{ r,
      type_flags (nu_type new) flags ∗ um_result pv p new c s n w r }}.
  Proof.
    iIntros (Hv Hn Hdiff Hty Hrt) "Hworker Hsvc Hslot Hobject Hflags Hrecover Hheap".
    iDestruct (reserve_tracer with "Hheap") as "[Htrace Hclose]".
    iApply (wp_unicode_resize_private token _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hn Hdiff Hty
      with "Hworker Hsvc [Htrace] Hslot Hobject Hflags"); first by rewrite Hrt.
    iIntros "Hflags". rewrite /um_slot Hrt. iSplit.
    - iIntros "Htrace Hslot Hobject".
      iPoseProof (wp_PyErr_NoMemory_reserve with "Hrecover (Hclose Htrace)") as "Herr".
      iApply (wp_wand with "Herr"). iIntros (v') "[_ Hfailure]".
      iFrame "Hflags". iLeft. by iFrame.
    - iIntros (r Hnz) "Htrace Hslot Hprefix". iFrame "Hflags". iRight. iSplit; first done.
      iSplitL "Hclose Htrace"; first by iApply "Hclose".
      iExists r. by iFrame.
  Qed.
End Reserve.
