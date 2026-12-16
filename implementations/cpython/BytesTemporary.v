From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import Increment MemoryGC MemoryTable MemoryFrame MemoryApi
  GCReference UnicodeSized BytesWriter BytesResizeFrame BytesResizeStorage BytesNewFrame
  BytesNewRow BytesNewInit BytesNewAllocate BytesGrowth ObjectRelease BytesRelease.

Local Open Scope Z_scope.

Section Writer.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err R : iProp Σ).

  Definition temporary_entries f w g d e :=
    (growth_entries f w g ∗ bytes_constructor token d (ge_new_bytes g) ∗
      release_services (aligned_ticket token) (we_dec w) (bn_runtime d) e)%I.

  Lemma temporary_dispatch f w g d e N tbl :
    growth_entries f w g -∗
    fntbl_entry (ge_new_bytes g) (bytes_new_body d) -∗
    fntbl_entry (bn_size d) (bytes_size_body d) -∗ bytes_initializer d -∗
    fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) -∗
    release_entries (we_dec w) (bn_runtime d) e -∗
    fntbl_entry (re_free e) (memory_body (bn_runtime d) ObjectDomain FreeOp) -∗
    fixed_allocator N (bn_runtime d) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗
    free_callback (aligned_ticket token) ObjectDomain tbl -∗
    temporary_entries f w g d e.
  Proof.
    iIntros "Hg Hnew Hsize Hinit Halloc Hrelease Hfree #Htable Hmalloc Hdrop".
    iFrame "Hg". iSplitL "Hnew Hsize Hinit Halloc Hmalloc".
    - by iApply (dispatch_bytes_new with "Hnew Hsize Hinit Halloc Htable Hmalloc").
    - by iApply (dispatch_release with "Hrelease Hfree Htable Hdrop").
  Qed.

  (* A saturated static class count survives the new object's retain.
     The base object's destructor never decrements a heap type. *)
  Definition temporary_heap d e :=
    (low_count (bn_type d) (max_int u32) ∗
      release_fields (bn_runtime d) e (bn_type d))%I.

  Definition temporary_report d n Err :=
    (if bool_decide (Z.of_nat n > bytes_limit)
     then WP text_set (bn_set d) (bn_overflow d) (bn_overflow_msg d) {{ _, Err }}
     else WP Call (Val (bn_oom d)) [] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ Err }})%I.

  Definition temporary_errors d n Err R :=
    (if bool_decide (n ≤ 512)%nat then emp
     else tracer_disabled (bn_runtime d) -∗ R -∗ temporary_report d n
       (tracer_disabled (bn_runtime d) ∗ Err))%I.

  (* No service call on the small path. Overflows and failures retain
     the static fields. A successful growth holds the private bytes
     allocation until the cache writer finishes using it. *)
  Theorem temporary_writer f w g d e n Err R :
    temporary_entries f w g d e -∗ temporary_heap d e -∗ R -∗ temporary_errors d n Err R -∗
    writer_services f w n (temporary_heap d e ∗ Err) (temporary_heap d e ∗ R).
  Proof.
    iIntros "(Hg & Hnew & Hrelease) [Hclass [Htrace Hslots]] HR Herror".
    iApply (writer_with_bytes _ _ _ _ _ _ (max_int u32) with "Hg Hnew").
    rewrite /temporary_errors. case_bool_decide; first by iFrame.
    iFrame "Hclass". rewrite /bytes_paths /temporary_report.
    case_bool_decide.
    - iApply (wp_wand with "(Herror Htrace HR)"). iIntros (r) "[Htrace Herr] Hclass". by iFrame.
    - iSplit.
      + iApply (wp_wand with "(Herror Htrace HR)"). iIntros (r) "[$ [Htrace Herr]]".
        iIntros "Hclass". by iFrame.
      + iFrame "Htrace". iIntros "Htrace".
        iApply (writer_release_bytes with "Hrelease [$Htrace $Hslots]").
        iIntros "Hclass Hfields". iFrame "HR Hfields". done.
  Qed.
End Writer.
