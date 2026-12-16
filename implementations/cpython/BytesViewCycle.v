From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import Increment GCReference SequenceCheck ASCIIMask MemCopyModel
  BytesNewFrame BytesNewRow BytesNewMemory BytesNewAllocate BytesNewCopy BytesNew
  BytesGrowth ObjectRelease BytesTemporary BytesViewGuard BytesViewRow BytesViewRelease.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy.

Local Open Scope Z_scope.

Section Cycle.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition bytes_cycle_entries d e r new view drop :=
    (bytes_constructor token d new ∗ fntbl_entry (bn_copy d) memcpy_body ∗
      bytes_counted e view ∗ bytes_drop token d r drop)%I.

  Definition bytes_cycle_saved d r flags src q bs (R : iProp Σ) :=
    (src ↦{q} scan_bytes bs ∗ type_flags (bn_type d) flags ∗ temporary_heap d r ∗ R)%I.

  (* The same class and source memory survive both exits. On success
     the generated client reads from a fresh allocation, closes the
     loan, and releases the complete object before returning the byte. *)
  Theorem wp_client_copy_first_fresh client d e r new view drop src q iv bs flags
      (Err R : iProp Σ) :
    val_to_Z iv i64 = Some (Z.of_nat (length bs)) -> (2 ≤ length bs)%nat ->
    bytes_flag flags = true ->
    fntbl_entry client (impl_client_copy_first view new drop) -∗
    bytes_cycle_entries d e r new view drop -∗ bytes_bounds token (length bs) -∗
    src ↦{q} scan_bytes bs -∗ type_flags (bn_type d) flags -∗ temporary_heap d r -∗ R -∗
    (tracer_disabled (bn_runtime d) -∗ R -∗ temporary_report d (length bs)
      (tracer_disabled (bn_runtime d) ∗ Err)) -∗
    WP call_index client src iv {{ copy_result (byte_val <$> bs)
      (bytes_cycle_saved d r flags src q bs Err) (bytes_cycle_saved d r flags src q bs R) }}.
  Proof.
    iIntros (Hi Hlen Hflag) "Hfn ([Hnew Hsize] & Hcopy & Hview & Hdrop) Hbound
      Hsrc Hflags [Hclass [Htrace Hslots]] HR Herr".
    iApply (wp_copy_first _ _ _ _ _ _ _ _ _ _ Hi with "Hfn").
    iPoseProof (wp_PyBytes_FromStringAndSize_regular token d new src q iv _ (Some bs)
      (max_int u32) (tracer_disabled (bn_runtime d) ∗ Err)%I
      (tracer_disabled (bn_runtime d) ∗ R)%I Hi ltac:(lia) ltac:(lia)
      with "Hnew Hcopy Hsize Hbound Hclass [Htrace HR Herr] [$Hsrc]") as "Hcall".
    { rewrite /bytes_paths /temporary_report. case_bool_decide.
      - by iApply ("Herr" with "Htrace HR").
      - iSplit; first by iApply ("Herr" with "Htrace HR"). iFrame. by iIntros "$". }
    { done. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[[_ Hsrc] [[%Hv [[Htrace Herr] Hclass]]|Hfresh]]".
    - iLeft. by iFrame.
    - iDestruct "Hfresh" as (p [-> Hnz]) "(Htest & Hrecord & Hdata & Hclass & Htrace & HR)".
      iRight. iExists p. iFrame "Htest". iSplit; first done.
      iApply (wp_loaded_copy_view _ _ _ _ _ _ _ _ _ _ Hflag
        with "Hview Hdrop Hflags [$Htrace $Hslots] [Hrecord Hdata]").
      { rewrite -bytes_load_record. by iFrame. }
      iIntros "Hflags Hfields". iFrame "Hsrc Hflags HR Hfields". done.
  Qed.
End Cycle.
