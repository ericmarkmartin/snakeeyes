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

  Definition word_extent words := ly_size (mk_array_layout void* words).
  Definition method_extent k := word_extent (method_words k).

  Definition storage_ticket e t interp words R : iProp Σ :=
    (∀ mem, ⌜mem ≠ NULL_loc⌝ -∗ token ObjectDomain mem (word_extent words) -∗
      ∃ n threshold enabled, ⌜(n + 1)%Z ∈ i32⌝ ∗
        gc_controls (interpreter_gc interp) n threshold enabled ∗
        scheduler_service e (interpreter_gc interp) t
          (gc_controls (interpreter_gc interp) (n + 1) threshold enabled -∗ R (gc_object mem))
          (check_collection (n + 1) threshold enabled))%I.

  Definition method_ticket e t interp k := storage_ticket e t interp (method_words k).

  (* Both cases may use the same frame. Only the selected branch
     runs, and only a successful request produces a ticket. *)
  Definition storage_case a e t interp words R F : iProp Σ :=
    ((WP call_ptr (report_no_memory a) t {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ F }}) ∧
      storage_ticket e t interp words R)%I.

  Definition object_allocation_case a e t interp k := storage_case a e t interp (method_words k).

  Lemma wp_storage_block api bytes words size :
    Z.of_nat (word_extent words) = 16 + bytes ->
    val_to_Z size u64 = Some (16 + bytes)%Z ->
    malloc_api aligned_ticket ObjectDomain api -∗
    WP Call (Val api) [Val size] {{ r,
      ⌜val_to_loc r = Some NULL_loc⌝ ∨
      ∃ mem, ⌜val_to_loc r = Some mem ∧ mem ≠ NULL_loc⌝ ∗
        token ObjectDomain mem (word_extent words) ∗ word_array mem words }}.
  Proof.
    iIntros (Hword Hsize) "#Hapi".
    iPoseProof ("Hapi" $! size (16 + bytes)%Z with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (mem Hr) "[->|Hallocated]"; first by iLeft.
    iDestruct "Hallocated" as (data [Hnz [_ [Hlen _]]]) "[[%Halign Hticket] Hdata]".
    have Hextent : length data = word_extent words.
    { apply Nat2Z.inj. by rewrite Hword. }
    iEval (rewrite Hextent) in "Hticket".
    iRight. iExists mem. iSplit; first done. iFrame "Hticket". iExists data. by iFrame.
  Qed.

  Lemma wp_method_block api k size :
    val_to_Z size u64 = Some (16 + function_size k)%Z ->
    malloc_api aligned_ticket ObjectDomain api -∗
    WP Call (Val api) [Val size] {{ r,
      ⌜val_to_loc r = Some NULL_loc⌝ ∨
      ∃ mem, ⌜val_to_loc r = Some mem ∧ mem ≠ NULL_loc⌝ ∗
        token ObjectDomain mem (method_extent k) ∗ word_array mem (method_words k) }}.
  Proof. by apply wp_storage_block, method_request_size. Qed.

  Lemma storage_malloc_from_api a e t interp bytes words R F :
    Z.of_nat (word_extent words) = 16 + bytes ->
    malloc_api aligned_ticket ObjectDomain (object_malloc a) -∗
    storage_case a e t interp words R F -∗ storage_malloc a e t interp bytes words R F.
  Proof.
    intros Hextent. iIntros "Hapi Hcases" (size Hsize).
    iPoseProof (wp_storage_block _ _ _ _ Hextent Hsize with "Hapi") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr|Hallocated]".
    - iLeft. iSplit; first done. by iDestruct "Hcases" as "[$ _]".
    - iDestruct "Hallocated" as (mem [Hr Hnz]) "[Hticket Hwords]".
      iDestruct "Hcases" as "[_ Huse]".
      iDestruct ("Huse" with "[] Hticket") as (n threshold enabled Hinc) "[Hctrl Hsched]"; first done.
      iRight. iExists mem, n, threshold, enabled. by iFrame.
  Qed.

  Lemma method_malloc_from_api a e t interp k R F :
    malloc_api aligned_ticket ObjectDomain (object_malloc a) -∗
    object_allocation_case a e t interp k R F -∗ method_malloc a e t interp k R F.
  Proof. by apply storage_malloc_from_api, method_request_size. Qed.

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
  Lemma storage_ticket_atomic token e b get_type t interp words collecting word n threshold enabled
      busy err bits (R : loc -> iProp Σ) :
    let state := interpreter_gc interp in
    let active := check_collection (n + 1) threshold enabled in
    (n + 1)%Z ∈ i32 ->
    scheduler_entries e b get_type -∗ loc_in_bounds t 312 -∗
    collecting_access e state collecting -∗ breaker_access b t word -∗
    scheduler_state t collecting word busy err bits -∗ gc_controls state n threshold enabled -∗
    (∀ mem, ⌜mem ≠ NULL_loc⌝ -∗ token ObjectDomain mem (word_extent words) -∗
      scheduler_state t collecting word busy err (scheduled_bits active busy err bits) -∗
      gc_controls state (n + 1) threshold enabled -∗ R (gc_object mem)) -∗
    storage_ticket token e t interp words R.
  Proof.
    iIntros (state active Hinc)
      "Hentries Hbound Hload Haccess Hstate Hctrl Hrestore".
    iIntros (mem Hnz) "Hticket".
    iExists n, threshold, enabled. iSplit; first done. iFrame "Hctrl".
    iApply (allocating_scheduler with "Hentries Hbound Hload Haccess Hstate").
    by iApply ("Hrestore" with "[] Hticket").
  Qed.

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
  Proof. apply storage_ticket_atomic. Qed.
End Scheduling.
