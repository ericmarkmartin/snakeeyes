From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import GCLinkFields GCLinks GCTrackFrame GCTrack GCInsertion
  GCRoundtrip GCAllocFrame NoMemoryGuard NoMemoryApi ReserveState ReservePool
  ReserveHeap ReserveAllocation.

Local Open Scope Z_scope.

Definition tracked_pool pool p :=
  ReserveWorld (free_errors pool) (tracked_objects pool ++ [p]).

Section Reserve.
  Context `{!refinedcG Σ}.

  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation head := (young_head interp).
  Local Notation heap := (reserve_heap env c d t interp cls mt).
  Local Notation with_links := (reserve_heap_with env c d t interp cls mt).

  Definition recently_tracked pool p :=
    with_links (newest_node head (tracked_objects pool) p) (tracked_pool pool p) None.

  Definition pending_removal pool p :=
    with_links (removable_node head (tracked_objects (consume_reserve pool)) p)
      (consume_reserve pool) (Some (selected_error interp pool)).

  (* The counter and free list depend only on the reserve nodes. Once
     the tuple is removed the remaining generation is exactly the one
     obtained by consuming the original reserve. *)
  Lemma reserve_transition_remove pool p :
    plain_track_entries c (reserve_track d) -∗
    reserve_transition c d t interp (tracked_pool pool p)
      (newest_node head (tracked_objects pool) p)
      (removable_node head (tracked_objects (consume_reserve pool)) p).
  Proof.
    destruct pool as [[|q rest] objects].
    - iIntros "_ Hnewest". by iApply remove_newest.
    - iIntros "Htrack Hnewest Hctx Hfresh".
      iDestruct (extend_newest _ _ _ q with "Hnewest") as "[Htail Hclose]".
      iPoseProof (wp_plain_track_worker with "Htrack Hctx Htail Hfresh") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hq]". by iApply "Hclose".
  Qed.

  Definition removable_recovery a g :=
    (allocator_entries a c g ∗ plain_track_entries c (reserve_track d) ∗
      ∃ xdec dec inc init, reporter env (report_no_memory a) xdec dec ∗
        reuse_code env c d inc init)%I.

  Lemma prepare_removal a g pool p :
    removable_recovery a g -∗ recently_tracked pool p -∗
    prepared_recovery env c d t interp cls mt a g (tracked_pool pool p) (pending_removal pool p).
  Proof.
    iIntros "(Hentries & Htrack & %xdec & %dec & %inc & %init & Hreport & Hcode) Hheap".
    iFrame "Hentries". iExists (newest_node head (tracked_objects pool) p).
    iFrame "Hheap". iSplit; first by iApply close_newest.
    iIntros "Hheap".
    iPoseProof (reserve_transition_remove pool p with "Htrack") as "Hstep".
    iPoseProof (wp_report_reserve_with with "Hreport Hcode Hstep Hheap") as "Hcall".
    by destruct pool as [[|q rest] objects].
  Qed.
End Reserve.
