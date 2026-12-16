From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import GCInterpreter GCLinks GCTrackFrame GCTrack GCRoundtrip
  GCNewCode GCReference ReserveCells ListFreelist TupleSlots TupleArrayFrame TuplePoolFrame
  TuplePool TupleAlloc TupleNewFrame TupleNew TupleReturnCache TupleRollback.

Local Open Scope Z_scope.

Section Obtain.
  Context `{!refinedcG Σ}.

  Definition obtain_entries cache alloc a track rt api :=
    (fntbl_entry api (tuple_new_body a) ∗ fntbl_entry (ta_alloc a) (tuple_alloc_body alloc) ∗
      cache_entries cache (tu_pop alloc) ∗ plain_track_entries track (ta_track a) ∗
      ∃ helper, fntbl_entry (tc_new cache) (impl__Py_NewReference helper) ∗
        fntbl_entry helper (impl_new_reference rt))%I.

  (* Expose the actual popped address and bucket update. Track the new
     object with full pointer links so a later failure can unlink it. *)
  Theorem wp_obtain_tuple cache alloc a track rt api iv t interp p cls n k next head tail :
    tc_tls cache = thread_tls track -> val_to_Z iv i64 = Some n ->
    1 ≤ n ≤ 20 -> 1 ≤ k ->
    obtain_entries cache alloc a track rt api -∗ tracer_disabled rt -∗
    freelist_context (thread_tls track) t interp -∗ generation_field interp head -∗
    gc_tail head tail -∗ tuple_bucket_cells interp n k p -∗ cached_tuple_block p cls n next -∗
    WP Call (Val api) [Val iv] {{ v,
      ⌜v = val_of_loc p ∧ p.2 ≠ 0⌝ ∗ tracer_disabled rt ∗
      freelist_context (thread_tls track) t interp ∗ generation_field interp head ∗
      insertion Pointer head tail p ∗ tuple_bucket_cells interp n (k-1) next ∗
      cleared_tuple_block p cls n }}.
  Proof.
    iIntros (Htls Hv Hn Hk) "(Hmake & Halloc & Hpop & #Htrack & %helper & Hnew & Href)
      Htracer Hctx Hgen Htail [Hfirst Hk] (#Hp & Hcount & Htype & Hsize & Hfresh & Hlink & Hspace)".
    iPoseProof (loc_in_bounds_shorten _ _ 0 with "Hp") as "#Hp0"; first lia.
    iDestruct (loc_in_bounds_ptr_in_range with "Hp0") as %[Hlo _].
    change (1 ≤ p.2) in Hlo. have Hnz : p ≠ NULL_loc by intros ->.
    iApply (wp_PyTuple_New _ _ _ _ _ Hv with "Hmake"). rewrite decide_False; last lia.
    iApply (wp_tuple_alloc _ _ _ _ _ Hv with "Halloc"). rewrite /tuple_request decide_False; last lia.
    iApply (wp_maybe_freelist_pop cache t interp _ _ _ _ Hv ltac:(lia) with "Hpop").
    rewrite /cache_request Htls decide_True; last done.
    iFrame "Hctx". iIntros "(#Hint & Htls & Hfield)".
    iExists p. iFrame "Hfirst". iSplitR; first by iApply wp_if_precond_alloc.
    rewrite decide_False; last done.
    iExists next, k. iFrame "Hlink Hk". iSplit; first done. iSplit; first done.
    iIntros "Hfirst Hk Hlink".
    iPoseProof (wp__Py_NewReference with "Hnew Href Hcount Htracer") as "Hreset".
    iApply (wp_wand with "Hreset"). iIntros (u) "(Hlo & Hhi & Htracer)".
    iExists p. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
    rewrite decide_False; last done.
    iRight. iExists p. iSplit; first by iPureIntro; split; [done|lia].
    iSplit; first done. iSplitL "Hlink Hspace".
    { have -> : Z.to_nat n = S (Z.to_nat (n-1)) by lia.
      simpl. iFrame "Hspace". by iApply forget_word. }
    iIntros "Hslots".
    iPoseProof (wp_plain_track_worker track t interp head tail p _ with
      "Htrack [$Htls $Hfield $Hgen] Htail Hfresh") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[(Htls & Hfield & Hgen) Hgc]".
    iSplit; first by iPureIntro; split; [done|lia]. iFrame. by iFrame "Hint Hp".
  Qed.
End Obtain.
