From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Increment GCHeader GCReference GCTrackFrame
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve TupleReserve
  ObjectDrop ObjectRelease BytesNewFrame BytesNewRow BytesResizeStorage BytesTemporary
  UnicodeNewFrame UnicodeAllocator.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Lemma share_reserve_tracer w :
    heap w None -∗ tracer_disabled (reserve_runtime pool) ∗ heap w None.
  Proof.
    iIntros "Hw". iDestruct (lend_tracer with "Hw") as
      "[(#Hrt & #Htr & %Hlayout & %q & [Hleft Hright]) Hrestore]".
    iSplitL "Hleft".
    - iFrame "Hrt Htr". iSplit; first done. by iExists (q/2)%Qp.
    - iApply "Hrestore". iFrame "Hrt Htr". iSplit; first done. by iExists (q/2)%Qp.
  Qed.

  Lemma reserved_new_unicode u h w :
    runtime_global h = reserve_runtime pool ->
    recovery_entries env c pool (nu_nomemory u) -∗ heap w None -∗
    new_paths u h (recovery w) (heap w None).
  Proof.
    iIntros (Hrt) "Hcode Hheap". iSplit.
    - iPoseProof (wp_PyErr_NoMemory_reserve with "Hcode Hheap") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[-> $]". by rewrite val_to_of_loc.
    - rewrite Hrt. by iApply lend_tracer.
  Qed.

  Definition static_bytes_class d e :=
    (low_count (bn_type d) (max_int u32) ∗ object_slots (bn_type d) (re_slot e) (re_free e))%I.

  (* Only sizes whose exact storage fits the signed limit are used
     here. A first allocation or cache allocation failure sends the
     same clear pool through CPython's MemoryError reporter. *)
  Lemma reserve_temporary token f wr g d e n w :
    bn_runtime d = reserve_runtime pool -> Z.of_nat n ≤ bytes_limit ->
    temporary_entries token f wr g d e -∗ recovery_entries env c pool (bn_oom d) -∗
    static_bytes_class d e -∗ heap w None -∗
    writer_services f wr n (temporary_heap d e ∗ recovery w) (temporary_heap d e ∗ heap w None).
  Proof.
    iIntros (Hrt Hlimit) "Hentries Hcode [Hclass Hslots] Hheap".
    iDestruct (share_reserve_tracer with "Hheap") as "[Htracer Hheap]".
    iApply (temporary_writer with "Hentries [Htracer Hclass Hslots] Hheap").
    { rewrite /temporary_heap /release_fields Hrt. by iFrame. }
    rewrite /temporary_errors. case_bool_decide; first done.
    iIntros "Htracer Hheap". rewrite /temporary_report bool_decide_false; last lia.
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hcode Hheap") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> $]". iFrame "Htracer".
    by rewrite val_to_of_loc.
  Qed.
End Reserve.
