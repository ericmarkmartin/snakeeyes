From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Thread Raised GCInterpreter GCTrackFrame GCAllocRaw GCAllocFrame
  GCLinkControls GCScheduling GCLinkFrame GCSchedule GCAtomic NoMemoryGuard
  MemoryErrorCode ReserveState ReservePool ReserveHeap.

Local Open Scope Z_scope.

Record collector_state := CollectorState {
  allocations_count : Z;
  collection_threshold : Z;
  collection_enabled : Z;
  collection_busy : Z;
  breaker_bits : Z;
}.

Definition after_link z :=
  let n := allocations_count z + 1 in
  let active := check_collection n (collection_threshold z) (collection_enabled z) in
  CollectorState n (collection_threshold z) (collection_enabled z) (collection_busy z)
    (scheduled_bits active (collection_busy z) None (breaker_bits z)).

Lemma reserve_interpreter_size :
  ly_size struct__is = ly_size GCAllocCode.struct__is.
Proof. apply Nat2Z.inj. vm_compute. done. Qed.

Section Link.
  Context `{!refinedcG Σ}.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap e c d t interp cls mt).

  (* Scheduling reads the very same pending field that recovery
     updates on the other branch of the allocation. *)
  Lemma reserve_link_context w :
    heap w None -∗
    loc_in_bounds interp (ly_size GCAllocCode.struct__is) ∗
    thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗ gc_indicator t None ∗
    (thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗ gc_indicator t None -∗ heap w None).
  Proof.
    iIntros "(Hclass & Hpending & (#Hb & Htls & Hfield) & Hrest)".
    iSplit; first by rewrite -reserve_interpreter_size.
    iFrame "Htls Hfield". iSplitL "Hpending".
    { iDestruct "Hpending" as (v) "[Hcell %Hv]". iExists NULL_loc, v. by iFrame. }
    iIntros "Htls Hfield Herr". iFrame "Hclass".
    iSplitL "Herr".
    { iDestruct "Herr" as (p v) "[%Hv Hcell]". iExists v. by iFrame. }
    rewrite /reserve_store. iFrame "Hrest". by iFrame "Hb ∗".
  Qed.

  Variable collecting word : Z -> iProp Σ.

  Definition allocation_controls z : iProp Σ :=
    (gc_controls (interpreter_gc interp) (allocations_count z)
        (collection_threshold z) (collection_enabled z) ∗
      collecting (collection_busy z) ∗ word (breaker_bits z))%I.

  Definition link_service a sched b get_type : iProp Σ :=
    (link_entries a c sched ∗ scheduler_entries sched b get_type ∗
     collecting_access sched (interpreter_gc interp) collecting ∗ breaker_access b t word)%I.

  Lemma wp_link_reserved a sched b get_type p w z :
    (allocations_count z + 1) ∈ i32 ->
    link_service a sched b get_type -∗ heap w None -∗
    allocation_controls z -∗ prefix_space p -∗
    WP call_ptr (link_gc a) p {{ _, heap w None ∗ allocation_controls (after_link z) ∗ gc_fresh p }}.
  Proof.
    iIntros (Hinc) "(Hlink & Hsched & Hload & Haccess) Hw (Hctrl & Hbusy & Hbits) Hprefix".
    iDestruct (reserve_link_context with "Hw") as "(#Hb & Htls & Hfield & Herr & Hrestore)".
    iPoseProof (wp_link_atomic _ _ _ _ _ _ _ _ _ _ _ _ _ _ None _ Hinc with
      "Hlink Hsched Hb Htls Hfield Hprefix Hctrl Hload Haccess [$Hbusy $Herr $Hbits]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v)
      "(Htls & Hfield & Hfresh & Hctrl & Hbusy & Herr & Hbits)".
    iPoseProof ("Hrestore" with "Htls Hfield Herr") as "Hw".
    iFrame "Hw Hfresh". by iFrame.
  Qed.
End Link.
