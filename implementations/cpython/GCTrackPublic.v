From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCLinks GCTrackFrame GCTrack
  GCObserveCode GCObserveBits GCObserve.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tracking_env := TrackingEnv {
  tracking_test : loc;
  tracking_worker : loc;
  tracking_file : loc;
  tracking_func : loc;
  tracking_message : loc;
  tracking_fatal : loc
}.

Definition tracking_body (on : bool) d :=
  if on then impl_PyObject_GC_Track (tracking_file d) (tracking_func d)
    (tracking_message d) (tracking_fatal d) (tracking_test d) (tracking_worker d)
  else impl_PyObject_GC_UnTrack (tracking_test d) (tracking_worker d).

Definition tracking_entry (on : bool) d (a b : loc) :=
  (b <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a));
    if{IntOp i32, (if on then Some "#1" else None)}:
      Call (Val (tracking_test d)) [observed_object IsTracked b]
    then Goto (if on then "#2" else "#1")
    else Goto (if on then "#3" else "#2"))%E.

Definition tracking_action d (b : loc) :=
  (expr: Call (Val (tracking_worker d)) [observed_object IsTracked b]; Return VOID)%E.

Lemma tracking_code on d a b :
  let blocks := local_blocks (tracking_body on d) "op_raw" "op" a b in
  blocks !! "#0" = Some (tracking_entry on d a b) /\
  blocks !! "#1" = Some (tracking_action d b) /\
  (if on then blocks !! "#3" = Some (Goto "#1")
   else blocks !! "#2" = Some (Return VOID)%E).
Proof. by destruct on. Qed.

Section Tracking.
  Context `{!refinedcG Σ}.

  Definition tracking_entries on api d head :=
    (fntbl_entry api (tracking_body on d) ∗
      fntbl_entry (tracking_test d) (bit_body IsTracked head) ∗
      fntbl_entry head impl__Py_AS_GC)%I.

  Lemma wps_tracking_action d p a b blocks (Q : iProp Σ) :
    has_layout_loc b void* -> a ↦|void*| -∗ b ↦ val_of_loc p -∗
    WP call_ptr (tracking_worker d) p {{ _, Q }} -∗
    WPs tracking_action d b {{ blocks, local_post a b (λ _, Q) }}.
  Proof.
    iIntros (Hb) "Ha Hb Hcall". rewrite /tracking_action. wps_bind.
    iApply (wp_observed_call _ IsTracked _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "HQ".
    iApply wps_exprs. iApply step_fupd_intro => //. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  (* A repeated UnTrack returns without calling the worker. A repeated
     Track takes a fatal path excluded by the public precondition. *)
  Lemma wp_tracking on api d head p k (Q : iProp Σ) :
    (on = true -> bit_value IsTracked k = false) ->
    tracking_entries on api d head -∗ bit_cell IsTracked p k -∗
    (bit_cell IsTracked p k -∗
      if Bool.eqb on (bit_value IsTracked k) then Q
      else WP call_ptr (tracking_worker d) p {{ _, Q }}) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros (Hpre) "(Hfn & Htest & Hhead) Hcell Hnext".
    iApply (wp_one_local "op_raw" "op" with "Hfn"); [by destruct on|by destruct on|by destruct on|].
    iIntros (a b Ha) "Ha Hb".
    destruct (tracking_code on d a b) as (H0 & H1 & Hskip).
    iApply wps_goto; first exact H0. iNext. rewrite /tracking_entry.
    wps_bind. iPoseProof (read_local _ p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind.
    iApply (wp_observed_call _ IsTracked _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (wp_gc_bit IsTracked with "Htest Hhead Hcell") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hcell]".
    iSpecialize ("Hnext" with "Hcell"). iApply (wps_if _ _ _ _ _ _ _ _ Hr).
    destruct on.
    - rewrite (Hpre eq_refl). iApply wps_goto; first exact Hskip.
      iNext. iApply wps_goto; first exact H1. iNext.
      by iApply (wps_tracking_action _ _ _ _ _ _ Hb with "Ha Hb Hnext").
    - destruct (bit_value IsTracked k).
      + iApply wps_goto; first exact H1. iNext.
        by iApply (wps_tracking_action _ _ _ _ _ _ Hb with "Ha Hb Hnext").
      + iApply wps_goto; first exact Hskip. iNext. iApply wps_return.
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  Theorem wp_PyObject_GC_Track e api d t interp head tail p :
    tracking_entries true api d (as_gc e) -∗ track_entries e (tracking_worker d) -∗
    track_context e t interp head -∗ gc_tail head tail -∗ gc_fresh p -∗
    WP call_ptr api p {{ _, track_context e t interp head ∗ gc_inserted head tail p }}.
  Proof.
    iIntros "Hfn Hworker Hctx Htail [Hnext Hprev]".
    iApply (wp_tracking _ _ _ _ _ (Numeric 0) _ with "Hfn Hnext"); first done.
    iIntros "Hnext".
    by iApply (wp__PyObject_GC_TRACK with "Hworker Hctx Htail [$Hnext $Hprev]").
  Qed.

  Theorem wp_PyObject_GC_Track_append e api d t interp head objects p :
    tracking_entries true api d (as_gc e) -∗ track_entries e (tracking_worker d) -∗
    track_context e t interp head -∗ gc_generation head objects -∗ gc_fresh p -∗
    WP call_ptr api p {{ _, track_context e t interp head ∗ gc_generation head (objects ++ [p]) }}.
  Proof.
    iIntros "Hfn Hworker Hctx Hgen Hfresh".
    iDestruct (gc_chain_tail _ _ _ p with "Hgen") as (tail) "[Htail Hclose]".
    iPoseProof (wp_PyObject_GC_Track with "Hfn Hworker Hctx Htail Hfresh") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hctx Hinserted]".
    iFrame "Hctx". by iApply "Hclose".
  Qed.

  Theorem wp_PyObject_GC_UnTrack_idle api d head p :
    tracking_entries false api d head -∗ bit_cell IsTracked p (Numeric 0) -∗
    WP call_ptr api p {{ _, bit_cell IsTracked p (Numeric 0) }}.
  Proof.
    iIntros "Hfn Hnext".
    iApply (wp_tracking _ _ _ _ _ (Numeric 0) _ with "Hfn Hnext"); first done.
    iIntros "Hnext". done.
  Qed.
End Tracking.
