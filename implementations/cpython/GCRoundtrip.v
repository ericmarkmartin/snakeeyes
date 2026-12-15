From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary GC.
From SnakeEyes.Examples.GC Require Import Proof.
From SnakeEyes.CPython Require Import GCTrackCode GCLinks GCTrackFrame GCTrack
  GCObserveBits GCObserve GCTrackPublic GCSubject GCUnlinkCode GCPlainLinks GCUnlinkSteps GCUnlink.

Local Open Scope Z_scope.

Section Reversible.
  Context `{!refinedcG Σ}.
  Variable e : track_env.
  Variable u : unlink_env.
  Variable t interp head tail p : loc.

  (* Both helpers have checked specializations on this domain. Direct
     casts keep the previous pointer for the later removal. *)
  Definition plain_track_entries api :=
    (fntbl_entry api (track_body e) ∗
     fntbl_entry (set_next e) impl__PyGCHead_SET_NEXT ∗
     fntbl_entry (set_prev e) impl_snakeeyes_gc_plain_set_prev ∗
     fntbl_entry (get_interpreter e) (impl__PyInterpreterState_GET (get_thread e)) ∗
     fntbl_entry (get_thread e) (impl__PyThreadState_GET (thread_tls e)) ∗
     fntbl_entry (as_gc e) impl__Py_AS_GC)%I.

  Lemma wp_plain_track_worker api :
    plain_track_entries api -∗ track_context e t interp head -∗
    gc_tail head tail -∗ gc_fresh p -∗
    WP call_ptr api p {{ _, track_context e t interp head ∗ insertion Pointer head tail p }}.
  Proof.
    iIntros "(Hapi & Hnext & Hprev & Hinterp & Hthread & Hasgc) Hctx Htail Hfresh".
    iApply (wp_track_services Pointer e with "[Hapi Hnext Hprev Hinterp Hthread Hasgc] Hctx Htail Hfresh").
    iFrame. iIntros (h dest) "Hcell Hlink".
    iPoseProof (wp_plain_set _ _ _ (Numeric 0) _ ltac:(done)
      with "Hprev [] Hcell Hlink") as "Hcall"; first iApply valid_link.
    iApply (wp_wand with "Hcall"). by iIntros (v) "[_ $]".
  Qed.

  Definition reversible_cells (b : bool) : iProp Σ :=
    if b then insertion Pointer head tail p else (gc_tail head tail ∗ gc_fresh p)%I.

  Definition reversible_entries (on : bool) api d : iProp Σ :=
    (tracking_entries on api d (as_gc e) ∗
      if on then plain_track_entries (tracking_worker d)
      else fntbl_entry (tracking_worker d) (untrack_body u (as_gc e)) ∗ unlink_entries u)%I.

  Lemma wp_reversible_links on old api d :
    (on = true -> old = false) ->
    reversible_entries on api d -∗ track_context e t interp head -∗ reversible_cells old -∗
    WP call_ptr api p {{ _, track_context e t interp head ∗ reversible_cells on }}.
  Proof.
    iIntros (Hready) "[Hfn Hworker] Hctx Hcells".
    destruct on.
    - rewrite (Hready eq_refl). iDestruct "Hcells" as "[Htail [Hnext Hprev]]".
      iApply (wp_tracking true _ _ _ _ (Numeric 0) _ with "Hfn Hnext"); first done.
      iIntros "Hnext".
      by iApply (wp_plain_track_worker with "Hworker Hctx Htail [$Hnext $Hprev]").
    - destruct old.
      + iDestruct "Hworker" as "[Hworker Henv]".
        iPoseProof (wp_PyObject_GC_UnTrack with "Hfn Hworker Henv Hcells") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "H". by iFrame.
      + iDestruct "Hcells" as "[Htail [Hnext Hprev]]".
        iPoseProof (wp_PyObject_GC_UnTrack_idle with "Hfn Hnext") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "Hnext". by iFrame.
  Qed.

  Context {E : Type}.
  Variable rest : bool -> bool -> option E -> iProp Σ.
  Variable traversal : iProp Σ.

  Definition reversible_runtime (s : gc_state bool) err :=
    (track_context e t interp head ∗ reversible_cells (payload s) ∗
      rest (enabled s) (collecting s) err)%I.

  Lemma wp_reversible_api on api d :
    reversible_entries on api d -∗
    tracking_api reversible_runtime subject_model (subject_relinkable p traversal) on api.
  Proof.
    iIntros "#Hentries !>" (h x [auto busy old] err Hcan)
      "[-> Htraverse] (Hctx & Hcells & Hrest)".
    destruct Hcan as (bits & Hb & Hready).
    change (Some (GCBits old false) = Some bits) in Hb. injection Hb as <-.
    iPoseProof (wp_reversible_links on old _ _ Hready with "Hentries Hctx Hcells") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hctx Hafter]".
    iSplitL "Htraverse"; first by iFrame.
    iExists (GCState auto busy on). iSplit; last by iFrame.
    iPureIntro. exists (GCBits old false), on. by destruct old, on.
  Qed.

  Theorem wp_reversible_client on client api d :
    fntbl_entry client (tracking_client on api) -∗ reversible_entries on api d -∗
    tracking_api reversible_runtime subject_model (subject_relinkable p traversal) on client.
  Proof.
    iIntros "Hclient Hentries". iApply (wp_track with "Hclient").
    by iApply (wp_reversible_api with "Hentries").
  Qed.

  Lemma wp_reversible_step on client old auto busy err :
    (on = true -> old = false) ->
    tracking_api reversible_runtime subject_model (subject_relinkable p traversal) on client -∗
    traversal -∗ reversible_runtime (GCState auto busy old) err -∗
    WP call_ptr client p {{ _, traversal ∗ reversible_runtime (GCState auto busy on) err }}.
  Proof.
    iIntros (Hready) "#Hapi Htraverse Hr".
    iSpecialize ("Hapi" $! p tt (GCState auto busy old) err with "[] [Htraverse] Hr").
    { iPureIntro. by exists (GCBits old false). }
    { by iFrame. }
    iApply (wp_wand with "Hapi"). iIntros (v) "[[_ Htraverse] H]".
    iDestruct "H" as (after Hstep) "Hs".
    destruct Hstep as (bits & b & _ & _ & Hb & ->).
    change (Some (GCBits b false) = Some (GCBits on (finalized bits))) in Hb.
    injection Hb as -> _. by iFrame.
  Qed.

  Theorem wp_untrack_twice add_client add_api add remove_client remove_api remove
      query_client query_api env test auto busy err :
    fntbl_entry add_client (tracking_client true add_api) -∗
    reversible_entries true add_api add -∗
    fntbl_entry remove_client (tracking_client false remove_api) -∗
    reversible_entries false remove_api remove -∗
    fntbl_entry query_client (observe_client IsTracked query_api) -∗
    observation_entries IsTracked query_api env test (as_gc e) -∗
    traversal -∗ subject_receiver p p tt -∗ reversible_runtime (GCState auto busy false) err -∗
    WP call_ptr add_client p {{ _,
      WP call_ptr remove_client p {{ _,
        WP call_ptr remove_client p {{ _,
          WP call_ptr query_client p {{ v,
            ⌜val_to_Z v i32 = Some 0⌝ ∗ traversal ∗ subject_receiver p p tt ∗
              reversible_runtime (GCState auto busy false) err }} }} }} }}.
  Proof.
    iIntros "Hadd Hadd_entries Hremove Hremove_entries Hquery Hquery_entries Ht Hp Hr".
    iPoseProof (wp_reversible_client true with "Hadd Hadd_entries") as "#Hon".
    iPoseProof (wp_reversible_client false with "Hremove Hremove_entries") as "#Hoff".
    iPoseProof (wp_subject_observation p head tail e t interp rest IsTracked
      with "Hquery Hquery_entries") as "#Hobs".
    iPoseProof (wp_reversible_step true _ false _ _ _ ltac:(done) with "Hon Ht Hr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Ht Hr]".
    iPoseProof (wp_reversible_step false _ true _ _ _ ltac:(done) with "Hoff Ht Hr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Ht Hr]".
    iPoseProof (wp_reversible_step false _ false _ _ _ ltac:(done) with "Hoff Ht Hr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (w) "[Ht Hr]".
    iPoseProof (wp_observe_known (subject_runtime p head tail e t interp rest)
      subject_model (subject_receiver p) IsTracked query_client p tt
      (GCState auto busy false) err true (Some (GCBits false false))
      ltac:(done) ltac:(done) with "Hobs Hp Hr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (s) "(%Hs & Hp & Hr)".
    iFrame "Ht Hp". iSplit; done.
  Qed.
End Reversible.
