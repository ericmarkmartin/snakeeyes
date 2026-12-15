From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import GCInterpreter GCFunction GCAllocRaw GCAllocFrame GCLinkControls
  GCScheduling GCSchedule GCAtomic GCAllocLink MemoryTable MemoryFrame MemoryApi.

Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (F : iProp Σ) (R : loc -> iProp Σ).

  (* The generic API leaves alignment up to the implementation.
     CPython stores words in these blocks, so its callback must
     supply this extra pure fact alongside each allocation ticket. *)
  Definition aligned_ticket d mem n : iProp Σ :=
    (⌜has_layout_loc mem void*⌝ ∗ token d mem n)%I.

  Definition method_extent k := ly_size (mk_array_layout void* (method_words k)).

  Definition method_ticket e t interp k R : iProp Σ :=
    (∀ mem, ⌜mem ≠ NULL_loc⌝ -∗ token ObjectDomain mem (method_extent k) -∗
      ∃ n threshold enabled, ⌜(n + 1)%Z ∈ i32⌝ ∗
        gc_controls (interpreter_gc interp) n threshold enabled ∗
        scheduler_service e (interpreter_gc interp) t
          (gc_controls (interpreter_gc interp) (n + 1) threshold enabled -∗ R (gc_object mem))
          (check_collection (n + 1) threshold enabled))%I.

  (* Both cases may use the same frame. Only the selected branch
     runs, and only a successful request produces a ticket. *)
  Definition object_allocation_case a e t interp k R F : iProp Σ :=
    ((WP call_ptr (report_no_memory a) t {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ F }}) ∧
      method_ticket e t interp k R)%I.

  Lemma wp_method_block api k size :
    val_to_Z size u64 = Some (16 + function_size k)%Z ->
    malloc_api aligned_ticket ObjectDomain api -∗
    WP Call (Val api) [Val size] {{ r,
      ⌜val_to_loc r = Some NULL_loc⌝ ∨
      ∃ mem, ⌜val_to_loc r = Some mem ∧ mem ≠ NULL_loc⌝ ∗
        token ObjectDomain mem (method_extent k) ∗ word_array mem (method_words k) }}.
  Proof.
    iIntros (Hsize) "#Hapi".
    iPoseProof ("Hapi" $! size (16 + function_size k)%Z with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (mem Hr) "[->|Hallocated]"; first by iLeft.
    iDestruct "Hallocated" as (data [Hnz [_ [Hlen _]]]) "[[%Halign Hticket] Hdata]".
    have Hextent : length data = method_extent k.
    { apply Nat2Z.inj. by rewrite /method_extent method_request_size. }
    iEval (rewrite Hextent) in "Hticket".
    iRight. iExists mem. iSplit; first done. iFrame "Hticket". iExists data. by iFrame.
  Qed.

  Lemma method_malloc_from_api a e t interp k R F :
    malloc_api aligned_ticket ObjectDomain (object_malloc a) -∗
    object_allocation_case a e t interp k R F -∗ method_malloc a e t interp k R F.
  Proof.
    iIntros "Hapi Hcases" (size Hsize).
    iPoseProof (wp_method_block _ _ _ Hsize with "Hapi") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr|Hallocated]".
    - iLeft. iSplit; first done. by iDestruct "Hcases" as "[$ _]".
    - iDestruct "Hallocated" as (mem [Hr Hnz]) "[Hticket Hwords]".
      iDestruct "Hcases" as "[_ Huse]".
      iDestruct ("Huse" with "[] Hticket") as (n threshold enabled Hinc) "[Hctrl Hsched]"; first done.
      iRight. iExists mem, n, threshold, enabled. by iFrame.
  Qed.

  Theorem wp_method_malloc N rt tbl a e t interp k R F :
    fntbl_entry (object_malloc a) (memory_body rt ObjectDomain MallocOp) -∗
    fixed_allocator N rt ObjectDomain tbl -∗ malloc_callback aligned_ticket ObjectDomain tbl -∗
    object_allocation_case a e t interp k R F -∗ method_malloc a e t interp k R F.
  Proof.
    iIntros "Hapi Htable Hcallback Hcases".
    iPoseProof (wp_malloc_api with "Hapi Htable Hcallback") as "Hmalloc".
    by iApply (method_malloc_from_api with "Hmalloc Hcases").
  Qed.
End Allocation.

Section Scheduling.
  Context `{!refinedcG Σ}.

  (* A successful request gives back its ownership ticket,
     without giving the scheduler access to the object's bytes. *)
  Lemma method_ticket_atomic token e b get_type t interp k collecting word n threshold enabled
      busy err bits (R : loc -> iProp Σ) :
    let state := interpreter_gc interp in
    let active := check_collection (n + 1) threshold enabled in
    (n + 1)%Z ∈ i32 ->
    scheduler_entries e b get_type -∗ loc_in_bounds t 312 -∗
    collecting_access e state collecting -∗ breaker_access b t word -∗
    scheduler_state t collecting word busy err bits -∗ gc_controls state n threshold enabled -∗
    (∀ mem, ⌜mem ≠ NULL_loc⌝ -∗ token ObjectDomain mem (method_extent k) -∗
      scheduler_state t collecting word busy err (scheduled_bits active busy err bits) -∗
      gc_controls state (n + 1) threshold enabled -∗ R (gc_object mem)) -∗
    method_ticket token e t interp k R.
  Proof.
    iIntros (state active Hinc)
      "Hentries Hbound Hload Haccess Hstate Hctrl Hrestore".
    iIntros (mem Hnz) "Hticket".
    iExists n, threshold, enabled. iSplit; first done. iFrame "Hctrl".
    iApply (allocating_scheduler with "Hentries Hbound Hload Haccess Hstate").
    by iApply ("Hrestore" with "[] Hticket").
  Qed.
End Scheduling.
