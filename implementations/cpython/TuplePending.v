From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment GCInterpreter GCLinks GCTrackFrame ObjectDropType
  ListFreelist NoMemoryGuard ReserveState ReservePool ReserveHeap TuplePoolFrame TuplePushFrame
  TupleFreeFrame TupleReturnCache TupleVacantDrop TupleRollback TupleObtain TupleReserve
  GCInsertion ReserveRollback.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.

  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c d t interp cls mt).
  Local Notation recent := (recently_tracked env c d t interp cls mt).
  Local Notation pending := (pending_removal env c d t interp cls mt).

  Lemma wp_obtain_reserved cache alloc a api iv p ty n k next pool :
    tc_tls cache = thread_tls c -> val_to_Z iv i64 = Some n ->
    1 ≤ n ≤ 20 -> 1 ≤ k ->
    obtain_entries cache alloc a c (reserve_runtime d) api -∗
    heap pool None -∗ tuple_bucket_cells interp n k p -∗ cached_tuple_block p ty n next -∗
    WP Call (Val api) [Val iv] {{ v,
      ⌜v = val_of_loc p ∧ p.2 ≠ 0⌝ ∗ recent pool p ∗
      tuple_bucket_cells interp n (k-1) next ∗ cleared_tuple_block p ty n }}.
  Proof.
    iIntros (Htls Hv Hn Hk) "Hnew (Hclass & Hpending & Hctx & Hhead & Hnum & Hfree &
      Htype & Hcount & Htrace & Hgen & Hg) Hbucket Hblock".
    iEval (rewrite reserve_cache_context) in "Hctx".
    iDestruct (split_gc_tail with "Hg") as (tail) "[Htail Hprefix]".
    iPoseProof (wp_obtain_tuple _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Htls Hv Hn Hk with "Hnew Htrace Hctx Hgen Htail Hbucket Hblock") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & Htrace & Hctx & Hgen & Hinsert & $ & $)".
    iEval (rewrite -reserve_cache_context) in "Hctx".
    iFrame "Hclass Hpending Hctx Hhead Hnum Hfree Htype Hcount Htrace Hgen".
    iExists tail. by iFrame.
  Qed.

  (* Between allocation and cancellation an exception may have been
     linked immediately after p. The untrack worker repairs that link
     while the pending reference stays owned by the same thread. *)
  Lemma wp_cancel_pending e push api p n k next b pool :
    push_tls push = thread_tls c -> td_runtime e = reserve_runtime d ->
    1 ≤ n ≤ 20 -> 1 ≤ k ≤ 2000 -> 50 < b ->
    rollback_entries e push api -∗ pending pool p -∗ drop_budget t b -∗
    destructor_slot (push_base push) (td_self e) -∗ low_count (push_base push) (max_int u32) -∗
    tuple_bucket_cells interp n (k-1) next -∗ cleared_tuple_block p (push_base push) n -∗
    WP call_ptr api p {{ _,
      recovered env c d t interp cls mt pool ∗ drop_budget t b ∗
      destructor_slot (push_base push) (td_self e) ∗ low_count (push_base push) (max_int u32) ∗
      tuple_bucket_cells interp n k p ∗ cached_tuple_block p (push_base push) n next }}.
  Proof.
    iIntros (Htls Hrt Hn Hk Hb) "Hdrop (Hclass & Hpending & Hctx & Hhead & Hnum & Hfree &
      Htype & Hcount & Htrace & Hgen & %succ & %pred & Hinsert & Hclose)
      Hbudget Hslot Hcls Hbucket Hblock".
    iEval (rewrite reserve_cache_context -Htls) in "Hctx".
    iEval (rewrite -Hrt) in "Htrace".
    iPoseProof (wp_tuple_rollback e push api t interp p n (k-1) next b succ pred
      Hn ltac:(lia) Hb with "Hdrop [$Hbudget $Hslot $Htrace] Hctx Hcls Hbucket Hinsert Hblock") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (v) "(($ & $ & Htrace) & Hctx & $ & Hbucket & Htail & $)".
    replace (k - 1 + 1) with k by lia. iFrame "Hbucket".
    iEval (rewrite Htls -reserve_cache_context) in "Hctx".
    iEval (rewrite Hrt) in "Htrace".
    iPoseProof ("Hclose" with "Htail") as "Hg". iFrame "Hclass Hpending". by iFrame.
  Qed.
End Reserve.
