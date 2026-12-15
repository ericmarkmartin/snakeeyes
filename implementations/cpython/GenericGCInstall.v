From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Memory ObjectInit.
From SnakeEyes.Iris Require Import Ownership ObjectInit.
From SnakeEyes.CAPI Require Import Unary Memory ObjectInit.
From SnakeEyes.CPython Require Import ReferenceCounts GCHeader GCTrackFrame GCAllocFrame
  NoMemoryGuard ReserveState ReservePool ReserveHeap ReserveLink MemoryGC
  InitFrame InitApi InitGraph InitReserve GenericWorker GenericHeader GenericInstall
  GenericGCStorage GenericGCWorker GenericGCModel.

Section Install.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Variable collecting word : Z -> iProp Σ.
  Local Notation m := (tracked_model profile interp).
  Local Notation inner := (instance_model (inner_profile profile) interp).
  Local Notation heap := (instance_runtime γ e c d t interp error_class mt).
  Local Notation runtime := (tracked_runtime γ e c d t interp error_class mt collecting word).
  Local Notation borrow := (counted_receiver γ (λ p : loc, p)).
  Local Notation fresh := (instance_owner γ (gc_body_ticket token)).
  Local Notation before := (alloc_postcondition c_target inner heap borrow NULL_loc fresh zero_byte).
  Local Notation result := (alloc_postcondition c_target m runtime borrow NULL_loc fresh zero_byte).

  Definition waiting_for_track track h cls w l n p : iProp Σ :=
    if decide (p = NULL_loc) then result h cls w l n p else
      (WP call_ptr track p {{ _, result h cls w l n p }})%I.

  (* After the header writes the address is already in the graph.
     The final conditional call publishes it in the GC generation. *)
  Lemma wp_track_instance track h cls w l n p :
    p ≠ NULL_loc -> track_entries c track -∗ gc_fresh p -∗
    allocation_controls interp collecting word (after_link (collector w)) -∗
    before h cls (instances w) (body_layout l) n p -∗
    waiting_for_track track h cls w l n p.
  Proof.
    iIntros (Hnz) "Htrack Hgc Hctrl [Hh H]".
    iDestruct "H" as (out after Hstep) "[Hheap Hfresh]".
    destruct out as [x|err]; last by iDestruct "Hfresh" as %->.
    iDestruct "Hfresh" as "[_ Hfresh]".
    iAssert (⌜p = x⌝)%I as %<-. { iDestruct "Hfresh" as "[$ _]". }
    change (installed inner cls (shape l n) (instances w) p after) in Hstep.
    destruct Hstep as [Hnew [Hafter Hheader]].
    change (after = with_instance cls (shape l n) (instances w) p) in Hafter. subst after.
    rewrite /waiting_for_track decide_False; last done.
    iPoseProof (wp_register_instance with "Htrack Hheap Hgc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hheap".
    iFrame "Hh". iExists (Returned p), (tracked_allocation cls (shape l n) w p).
    iSplit.
    { iPureIntro. split; first done. split; done. }
    iSplitL "Hheap Hctrl"; first by iFrame.
    by iFrame.
  Qed.

  Definition gc_worker_entries a track : iProp Σ :=
    (∃ link sched b get_type,
       ⌜generic_link a = link_gc link⌝ ∗
       link_service c t interp collecting word link sched b get_type ∗ track_entries c track)%I.

  Lemma wp_gc_worker_install a track h i n cls l w :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    (allocations_count (collector w) + 1)%Z ∈ i32 ->
    val_to_Z i i64 = Some n -> profile cls = Some l ->
    is_class (live_objects (instances w)) cls -> generic_fits c_target l n ->
    gc_worker_entries a track -∗ variable_entries (generic_init a) -∗
    recovery_entries e c d (report_oom (generic_init a)) -∗
    borrow h cls -∗ runtime w None -∗
    gc_worker_install token a h i l n (waiting_for_track track h cls w l n).
  Proof.
    iIntros (Hrt Hinc Hi Hl Hclass Hfit) "Hentries Hinit Hoom Hh [[Htable Hpool] Hctrl]".
    iSplit.
    - iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hpool") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hpool]".
      iSplit; first done. rewrite /waiting_for_track decide_True; last done. iFrame "Hh".
      iExists (Raised (selected_error interp (error_pool (instances w)))), (tracked_failure w).
      iSplit; first done. rewrite /tracked_runtime /instance_runtime /tracked_failure /with_failure /=.
      by iFrame.
    - iIntros (p Hnz) "Hprefix".
      iDestruct "Hentries" as (link sched b get_type Heq) "[Hlink Htrack]".
      rewrite Heq.
      iPoseProof (wp_link_reserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinc
        with "Hlink Hpool Hctrl Hprefix") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "(Hpool & Hctrl & Hgc)".
      iIntros "Hdata".
      have Hlayout : layout_at inner (instances w) cls (body_layout l).
      { change (inner_profile profile cls = Some (body_layout l)). by rewrite /inner_profile Hl. }
      iPoseProof (wp_selected_init inner heap borrow fresh (gc_body_ticket token) a h p i cls
        (instances w) (body_layout l) n Hi Hnz Hlayout Hclass (body_layout_fits _ _ Hfit)
        ltac:(done) with "Hinit [] Hh [$Htable $Hpool] Hdata") as "Hinit".
      { by iApply init_graph. }
      iApply (wp_wand with "Hinit"). iIntros (u) "Hinstance".
      by iApply (wp_track_instance _ _ _ _ _ _ _ Hnz with "Htrack Hgc Hctrl Hinstance").
  Qed.
End Install.
