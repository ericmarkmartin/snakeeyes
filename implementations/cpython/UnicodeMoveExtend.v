From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve ObjectDrop ObjectRelease
  UnicodeClass UnicodeRecord UnicodeNewFrame UnicodeModifiable UnicodeJoinFrame UnicodeJoinMaximum
  UnicodeJoinSource UnicodeJoinText UnicodeCopyViews UnicodeCopyUnits UnicodeAppendExtend
  UnicodeAppendReserve UnicodeResizeGuard UnicodeMoveFrame UnicodeMovePrivate UnicodeMoveWorker
  UnicodeMoveReserve UnicodeMoveRelease UnicodeMoveSuffix.

Local Open Scope Z_scope.

Section Extend.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition um_extended pv new r flags c a q y b w :=
    (type_flags (nu_type new) flags ∗ object_slots (nu_type new) (re_slot r) (re_free r) ∗
      uj_source q y ∗ ua_space pv (failure w) (λ out,
        uj_plain token new out c (a ++ b) ∗ heap w None))%I.

  (* The two callers deliberately have different failure behavior.
     unicode_resize keeps the original slot. PyUnicode_Append then
     clears the slot and releases the last reference to its value. *)
  Theorem um_extend env e helper links m r pv p new c a q y b copy methods flags w (R : iProp Σ) :
    ua_resize env = ur_worker (um_resize e) -> nu_type new = mo_base m ->
    um_runtime e = reserve_runtime d ->
    (0 < ui_count y)%nat -> uj_text y b -> uj_aligned q y ->
    join_class c (ui_class y) = c -> Z.of_nat (length a + ui_count y) ≤ allocation_limit c ->
    um_worker_entries e m -∗ um_services token e helper links c -∗
    cc_entries (uj_copy (ua_common env)) copy methods y c -∗
    um_release token (ua_dec env) (um_runtime e) r p (nu_type new) c a -∗
    pointer_word pv p -∗ uj_plain token new p c a -∗ uj_source q y -∗
    type_flags (nu_type new) flags -∗ object_slots (nu_type new) (re_slot r) (re_free r) -∗
    recovery_entries oom gc d (um_error e) -∗ heap w None -∗
    (um_extended pv new r flags c a q y b w -∗ R) -∗
    ua_extend env pv q (length a) (ui_count y) (λ _, R).
  Proof.
    iIntros (Hresize Hty Hrt Hpositive Hy Hq Hclass Hfit)
      "Hworker Hsvc Hcopy Hrelease Hslot Hobject Hsource Hflags Hslots Hrecover Hheap Hnext".
    iIntros (v Hv).
    rewrite Hresize.
    iPoseProof (wp_unicode_resize_reserved token oom gc d t interp cls mt _ _ _ _ _ _ _ _ a _ _ _ _
      Hv ltac:(lia) ltac:(rewrite /character_count; lia) Hty Hrt with
      "Hworker Hsvc Hslot Hobject Hflags Hrecover Hheap") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (status) "[Hflags [[-> (Hslot & Hobject & Hfailure)]|
      (-> & Hheap & %out & %Hout & Hslot & Hprefix)]]".
    - iExists (-1). iSplit; first done. rewrite bool_decide_true; last lia.
      iDestruct (reserve_tracer with "Hfailure") as "[Htrace Hclose]".
      iEval (rewrite Hrt) in "Hrelease".
      iApply (um_cleanup with "Hrelease Hslot Hobject [$Htrace $Hslots]").
      iIntros "Hnull [Htrace Hslots]". iApply "Hnext". iFrame "Hsource Hslots Hflags". iLeft.
      iFrame "Hnull". by iApply "Hclose".
    - iExists 0. iSplit; first done. rewrite bool_decide_false; last lia.
      iExists out. iFrame "Hslot". iEval (rewrite take_ge; last lia) in "Hprefix".
      iApply (wp_um_suffix _ _ _ _ _ _ _ _ _ _ _ _ Hy Hq Hclass Hfit with "Hcopy Hsource Hprefix").
      iIntros "Hsource Hobject Hslot". iApply "Hnext". iFrame "Hsource Hflags Hslots". iRight.
      iExists out. by iFrame.
  Qed.
End Extend.
