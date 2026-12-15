From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields ExceptionCode Thread Indicator GCInterpreter GCTrackFrame
  GCAllocRaw GCAllocFrame GCLinkFields GCLinkControls GCScheduling GCLinkFrame GCLink
  GCBreaker GCSchedule.

Definition scheduled_bits (active : bool) busy (err : option loc) bits :=
  if active then
    if bool_decide (0 = busy) then
      if err is Some _ then bits else Z.lor bits 16
    else bits
  else bits.

Section Atomic.
  Context `{!refinedcG Σ}.
  Implicit Types (collecting word : Z -> iProp Σ).

  Definition scheduler_entries e b get_type : iProp Σ :=
    (fntbl_entry (pending_error e) (impl__PyErr_Occurred get_type) ∗
     fntbl_entry get_type impl_Py_TYPE ∗ breaker_entries b (schedule_gc e))%I.

  Definition gc_indicator t (err : option loc) : iProp Σ :=
    (∃ p, indicator_view (λ _ : unit, λ x, x) t tt err p)%I.

  Lemma read_gc_indicator api get_type t err :
    fntbl_entry api (impl__PyErr_Occurred get_type) -∗ fntbl_entry get_type impl_Py_TYPE -∗
    reads_ptr (gc_indicator t err) (call_ptr api t) (default NULL_loc err).
  Proof.
    iIntros "#Hapi #Htype".
    iPoseProof (wp__PyErr_Occurred (λ _ : unit, gc_indicator t) (λ _ : unit, λ x, x)
       api get_type t with "Hapi Htype []") as "#Hread".
    { iIntros "!>" (w ex) "H". iDestruct "H" as (p) "Hview".
      iExists p. iFrame. iIntros "Hview". by iExists p. }
    iPoseProof ("Hread" $! tt err) as "#Hresult". by destruct err.
  Qed.

  Definition collecting_access e state collecting : iProp Σ :=
    (□ ∀ busy, collecting busy -∗
      WP call_ptr (load_collecting e) (busy_flag state)
        {{ v, ⌜val_to_Z v i32 = Some busy⌝ ∗ collecting busy }})%I.

  Definition scheduler_state t collecting word busy err bits : iProp Σ :=
    (collecting busy ∗ gc_indicator t err ∗ word bits)%I.

  Lemma wp_probe_or_schedule e b get_type t collecting word busy err bits :
    scheduler_entries e b get_type -∗ loc_in_bounds t 312 -∗
    breaker_access b t word -∗ scheduler_state t collecting word busy err bits -∗
    exception_probe e t (scheduler_state t collecting word busy err
      (if err is Some _ then bits else Z.lor bits 16)).
  Proof.
    iIntros "(Hapi & Htype & Hbreaker) #Ht Haccess (Hbusy & Herr & Hword)".
    iPoseProof (read_gc_indicator _ _ t err with "Hapi Htype") as "#Hread".
    iApply ("Hread" with "Herr"). iIntros "Herr".
    iExists (default NULL_loc err). iSplit; first done.
    destruct err as [p|].
    - iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Herr" as (x) "(_ & _ & $)". }
      iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[id Hid].
      have Hnz : p ≠ NULL_loc by intros ->; discriminate.
      iSplitR; first by iApply wp_if_precond_alloc.
      rewrite bool_decide_false; last done. rewrite /schedule_result. by iFrame.
    - iSplitR; first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done.
      iPoseProof (wp_schedule_exclusive with "Hbreaker Ht Haccess Hword") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "Hword". by iFrame.
  Qed.

  Lemma scheduler_atomic e b get_type state t collecting word active busy err bits :
    scheduler_entries e b get_type -∗ loc_in_bounds t 312 -∗
    collecting_access e state collecting -∗ breaker_access b t word -∗
    scheduler_state t collecting word busy err bits -∗
    scheduler_service e state t
      (scheduler_state t collecting word busy err (scheduled_bits active busy err bits)) active.
  Proof.
    iIntros "Hentries #Ht #Hload Haccess Hstate". destruct active; last done.
    iDestruct "Hstate" as "(Hbusy & Herr & Hword)".
    iPoseProof ("Hload" with "Hbusy") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hbusy]".
    iExists busy. iSplit; first done. rewrite /scheduled_bits.
    destruct (bool_decide (0 = busy)); last by iFrame.
    by iApply (wp_probe_or_schedule e b get_type t collecting word busy err bits
      with "Hentries Ht Haccess [$Hbusy $Herr $Hword]").
  Qed.

  (* In the exclusive specialization all ordinary reads, the exception
     query and the eval-breaker logic are accounted for. The only
     external memory operations are the three atomic wrappers. *)
  Theorem wp_link_atomic a c e b get_type t interp p n threshold enabled
      collecting word busy err bits :
    (n + 1)%Z ∈ i32 -> link_entries a c e -∗ scheduler_entries e b get_type -∗
    loc_in_bounds interp (ly_size GCAllocCode.struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗ prefix_space p -∗
    gc_controls (interpreter_gc interp) n threshold enabled -∗
    collecting_access e (interpreter_gc interp) collecting -∗ breaker_access b t word -∗
    scheduler_state t collecting word busy err bits -∗
    WP call_ptr (link_gc a) p {{ _,
      thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗ gc_fresh p ∗
      gc_controls (interpreter_gc interp) (n + 1) threshold enabled ∗
      scheduler_state t collecting word busy err
        (scheduled_bits (check_collection (n + 1) threshold enabled) busy err bits) }}.
  Proof.
    iIntros (Hinc) "Hlink Hschedule #Hbound Htls Hfield Hprefix Hctrl Hload Haccess Hstate".
    iAssert (loc_in_bounds t 312) as "#Ht"; first by iDestruct "Hfield" as "[$ _]".
    iApply (wp__PyObject_GC_Link _ _ _ _ _ _ _ _ _ _ Hinc
      with "Hlink Hbound Htls Hfield Hprefix Hctrl").
    by iApply (scheduler_atomic with "Hschedule Ht Hload Haccess Hstate").
  Qed.
End Atomic.

Section Frame.
  Context `{!refinedcG Σ}.

  (* Allows the scheduler proof to supply just the conditional
     continuation of a particular successful allocation. *)
  Lemma scheduler_service_wand e state t (P Q : iProp Σ) active :
    scheduler_service e state t P active -∗ (P -∗ Q) -∗
    scheduler_service e state t Q active.
  Proof.
    iIntros "Hservice Hnext". destruct active; last by iApply "Hnext".
    iApply (wp_wand with "Hservice"). iIntros (v) "H".
    iDestruct "H" as (busy Hv) "H". iExists busy. iSplit; first done.
    destruct (bool_decide (0 = busy)); last by iApply "Hnext".
    iApply (wp_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (target ->) "[Hvalid H]".
    iExists target. iSplit; first done. iFrame "Hvalid".
    destruct (bool_decide (target = NULL_loc)); last by iApply "Hnext".
    iApply (wp_wand with "H"). iIntros (u) "HP". by iApply "Hnext".
  Qed.

  Lemma allocating_scheduler e b get_type state t collecting word n threshold enabled busy err bits
      (R : iProp Σ) :
    let active := check_collection (n + 1) threshold enabled in
    scheduler_entries e b get_type -∗ loc_in_bounds t 312 -∗
    collecting_access e state collecting -∗ breaker_access b t word -∗
    scheduler_state t collecting word busy err bits -∗
    (scheduler_state t collecting word busy err (scheduled_bits active busy err bits) -∗
      gc_controls state (n + 1) threshold enabled -∗ R) -∗
    scheduler_service e state t (gc_controls state (n + 1) threshold enabled -∗ R) active.
  Proof.
    iIntros (active) "Hentries Hbound Hload Haccess Hstate Hrestore".
    iPoseProof (scheduler_atomic _ _ _ _ _ _ _ active with
      "Hentries Hbound Hload Haccess Hstate") as "Hservice".
    by iApply (scheduler_service_wand with "Hservice Hrestore").
  Qed.
End Frame.
