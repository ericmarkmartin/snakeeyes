From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import Immortal Fields SequenceCheck
  GCHeader GCReference ObjectDropCode ObjectDropType ObjectDrop GCType GCLinks
  GCTrackFrame GCTrack GCTrackPublic GCUnlinkSteps GCUnlink GCControlState
  GCDeleteFrame GCDeleteCount GCDeleteMemory CapsuleCode CapsuleCheck
  CapsuleDealloc CapsuleObserve CapsuleStorage.

Local Open Scope string_scope.

Record capsule_drop := CapsuleDrop {
  cap_service : capsule_service;
  cap_runtime : loc;
  cap_slot : loc;
  cap_free : loc;
  cap_untrack : loc;
  cap_tracking : tracking_env;
  cap_unlink : unlink_env;
  cap_control : control_env;
  cap_delete : delete_env
}.

Section Drop.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : capsule_drop.
  Local Notation e := (cap_service d).
  Local Notation ty := (cap_base e).
  Local Notation head := (delete_as_gc (cap_delete d)).
  Local Notation data := (observation_data OwnCapsule e).

  Definition capsule_drop_entries api : iProp Σ :=
    (fntbl_entry api (impl__Py_Dealloc (cap_runtime d) (cap_type e)) ∗
      fntbl_entry (cap_type e) impl_Py_TYPE ∗
      fntbl_entry (cap_slot d) (impl_capsule_dealloc (cap_free d) (cap_untrack d)) ∗
      tracking_entries false (cap_untrack d) (cap_tracking d) head ∗
      fntbl_entry (tracking_worker (cap_tracking d)) (untrack_body (cap_unlink d) head) ∗
      unlink_entries (cap_unlink d) ∗ delete_entries (cap_control d) (cap_delete d) (cap_free d))%I.

  Definition capsule_context t interp flags n : iProp Σ :=
    (tracer_disabled (cap_runtime d) ∗ destructor_slot ty (cap_slot d) ∗
      gc_context (cap_control d) t interp ∗ collector_flags ty flags ∗
      allocation_count interp n)%I.

  (* A new capsule starts untracked. Installing a traversal function
     through CPython's internal API can also put it on the GC list. *)
  Definition capsule_links (links : option (loc * loc)) p : iProp Σ :=
    match links with
    | None => gc_fresh p
    | Some (succ, pred) => insertion Pointer succ pred p
    end.

  Definition unlinked (links : option (loc * loc)) : iProp Σ :=
    match links with
    | None => emp%I
    | Some (succ, pred) => gc_tail succ pred
    end.

  Lemma wp_untrack_capsule links p :
    tracking_entries false (cap_untrack d) (cap_tracking d) head -∗
    fntbl_entry (tracking_worker (cap_tracking d)) (untrack_body (cap_unlink d) head) -∗
    unlink_entries (cap_unlink d) -∗ capsule_links links p -∗
    WP call_ptr (cap_untrack d) p {{ _, unlinked links ∗ gc_fresh p }}.
  Proof.
    iIntros "Htrack Hworker Hunlink Hlinks".
    destruct links as [[succ pred]|].
    - by iApply (wp_PyObject_GC_UnTrack with "Htrack Hworker Hunlink Hlinks").
    - iDestruct "Hlinks" as "[Hnext Hprev]".
      iPoseProof (wp_PyObject_GC_UnTrack_idle with "Htrack Hnext") as "H".
      iApply (wp_wand with "H"). iIntros (v) "Hnext". by iFrame.
  Qed.

  (* The callback is read from the capsule after unlinking. It borrows
     the two addresses, returning the capsule words and a zero count.
     The deletion is then proved down to the object allocator boundary. *)
  Theorem wp_drop_capsule api t interp flags n links p cb x cell (Q : iProp Σ) :
    feature flags 16384 = true ->
    capsule_drop_entries api -∗ free_api token ObjectDomain (object_free (cap_delete d)) -∗
    capsule_context t interp flags n -∗ capsule_storage token p flags -∗
    capsule_links links p -∗ data p x cell -∗
    cap_word OwnCapsule p "destructor" (fn_loc cb) -∗
    (data p x cell -∗ WP call_ptr (fn_loc cb) p {{ _,
      data p x cell ∗ full_count p 0 1 ∗ Q }}) -∗
    WP call_ptr api p {{ _, capsule_context t interp flags (after_delete n) ∗
      unlinked links ∗ alloc_alive_loc ty ∗ Q }}.
  Proof.
    iIntros (Hgc) "(Hapi & Hget & Hslot & Htrack & Hworker & Hunlink & Hdel) Hfree
      (Htrace & Hdtor & Hctx & Hflags & Hn) Hstore Hlinks
      (((Htype & Halive & Hb) & Hptr & Hx) & Hcell & Hname) Hcb Hrun".
    iApply (wp__Py_Dealloc _ _ _ _ _ _ None with "Hapi Hget Htype Hdtor Htrace").
    iIntros "Htype Hdtor Htrace".
    iApply (wp_capsule_dealloc_at OwnCapsule with "Hslot").
    iPoseProof (wp_untrack_capsule with "Htrack Hworker Hunlink Hlinks") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Htail & Hnext & Hprev)".
    iExists (Some cb). iFrame "Hcb". iIntros "Hcb".
    iPoseProof ("Hrun" with "[$Htype $Halive $Hb $Hptr $Hx $Hcell $Hname]") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(Hdata & Hcount & HQ)".
    iDestruct (capsule_teardown with "Hdata Hcb Hcount Hstore") as "(Htype & Halive & Hblock)".
    iPoseProof (wp_PyObject_GC_Del _ _ _ _ _ _ _ _ _ _ _ Hgc with
      "Hdel Hfree Hctx Hn Htype Hflags Hblock Hnext Hprev") as "H".
    iApply (wp_wand with "H"). iIntros (u) "(Hctx & Hn & Hflags)".
    by iFrame.
  Qed.
End Drop.
