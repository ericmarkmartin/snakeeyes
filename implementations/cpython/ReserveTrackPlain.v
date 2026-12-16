From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import GCLinkFields GCLinks GCTrackFrame GCTrack GCInsertion
  GCRoundtrip GCAllocFrame NoMemoryGuard NoMemoryApi ReserveState ReservePool ReserveHeap
  ReserveAllocation ReserveRollback.

Local Open Scope Z_scope.

Section Recovery.
  Context `{!refinedcG Σ}.

  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation head := (young_head interp).
  Local Notation heap := (reserve_heap env c d t interp cls mt).
  Local Notation generation w := (gc_generation head (tracked_objects w)).

  (* All appends in a computation must agree on the same translation
     of the link setter. Here it preserves the pointer representation
     even when the caller only needs an ordinary generation. *)
  Lemma reserve_transition_plain pool :
    plain_track_entries c (reserve_track d) -∗
    reserve_transition c d t interp pool (generation pool) (generation (consume_reserve pool)).
  Proof.
    destruct pool as [[|p rest] objects]; first by iIntros "_ $".
    iIntros "Htrack Hg Hctx Hfresh".
    iDestruct (split_gc_tail with "Hg") as (tail) "[Htail Hclose]".
    iPoseProof (wp_plain_track_worker with "Htrack Hctx Htail Hfresh") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hinsert]".
    iApply ("Hclose" $! [p]). by iApply insertion_chain.
  Qed.

  Lemma prepare_plain_recovery a g pool :
    removable_recovery env c d a g -∗ heap pool None -∗
    prepared_recovery env c d t interp cls mt a g pool (recovered env c d t interp cls mt pool).
  Proof.
    iIntros "(Hentries & Htrack & %xdec & %dec & %inc & %init & Hreport & Hcode) Hheap".
    iFrame "Hentries". iExists (generation pool).
    iSplitL "Hheap"; first done. iSplit; first by iIntros "$".
    iIntros "Hheap".
    iPoseProof (reserve_transition_plain pool with "Htrack") as "Hstep".
    by iApply (wp_report_reserve_with with "Hreport Hcode Hstep Hheap").
  Qed.
End Recovery.
