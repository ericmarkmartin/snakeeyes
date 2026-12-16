From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary PointerArray.
From SnakeEyes.CPython Require Import SizeDispatch Payload Increment GCReference GCLinkFields ReserveCells
  GCLinks GCTrackFrame GCTrack GCTrackPublic GCUnlinkSteps GCUnlink ListFreelist
  ReleaseCode RecursionBudget Thread ThreadGet TupleArrayFrame TupleNewFrame TuplePushFrame
  TupleFreeCode TupleFreeFrame TupleFreeBudget TupleFreeRead TupleFreeLoop TupleFree
  TupleReturnCache.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition vacant_drop_entries e push :=
    (fntbl_entry (td_self e) (drop_body e) ∗
      fntbl_entry (td_size e) impl_Py_SIZE ∗
      current_entries (td_get e) (push_tls push) ∗
      (∃ dec, fntbl_entry (td_xdec e) (impl_Py_XDECREF dec)) ∗
      push_entries push (td_push e) ∗
      ∃ d u h, tracking_entries false (td_untrack e) d h ∗
        fntbl_entry (tracking_worker d) (untrack_body u h) ∗ unlink_entries u)%I.

  Definition drop_budget t b :=
    (loc_in_bounds t (ly_size struct__ts) ∗ signed_cell (remaining_address t) b ∗
      pointer_word (later_address t) NULL_loc)%I.

  Lemma release_holes api dec n (P : iProp Σ) :
    fntbl_entry api (impl_Py_XDECREF dec) -∗ P -∗
    release_slots api (repeat NULL_loc n) P.
  Proof.
    revert P. induction n as [|n IH]; intros P; first by iIntros "_ $".
    iIntros "#Hfn HP". iApply (IH with "Hfn").
    iApply (wp_wand with "[]"); first by iApply wp_hole_release.
    by iIntros (v) "_".
  Qed.

  (* All slots are holes, so no release here can reenter the runtime.
     A non-full bucket on entry will still accept the tuple on exit. *)
  Theorem wp_vacant_tupledealloc e push t interp p n k next b succ pred :
    1 ≤ n ≤ 20 -> 0 ≤ k < 2000 -> 50 < b ->
    vacant_drop_entries e push -∗
    freelist_context (push_tls push) t interp -∗ drop_budget t b -∗
    low_count (push_base push) (max_int u32) -∗ tuple_bucket_cells interp n k next -∗
    insertion Pointer succ pred p -∗ loc_in_bounds p (ly_size struct_tupleobject) -∗
    count_space p -∗ object_type p (push_base push) -∗ var_size p n -∗ tuple_cleared p n -∗
    WP call_ptr (td_self e) p {{ _,
      freelist_context (push_tls push) t interp ∗ drop_budget t b ∗
      low_count (push_base push) (max_int u32) ∗ tuple_bucket_cells interp n (k+1) p ∗
      gc_tail succ pred ∗ cached_tuple_block p (push_base push) n next }}.
  Proof.
    iIntros (Hn Hk Hb) "(Hfn & Hsize & #Hcurrent & (%dec & #Hdec) & #Hpush & Huntrack)
      (#Hint & Htls & Hfield) (#Ht & Hb & Hlater) Hcls Hbucket Hgc #Hp Hspace Htype Hn Hslots".
    have Hlen : Z.of_nat (length (repeat NULL_loc (Z.to_nat n))) = n.
    { rewrite repeat_length. lia. }
    have Hslots : repeat NULL_loc (Z.to_nat n) ≠ [].
    { intros H. rewrite H /= in Hlen. lia. }
    iApply (wp_tupledealloc _ _ _ _ Hslots with "Hfn Hsize Hp [Hn] Hslots").
    { by rewrite Hlen. }
    rewrite /drop_action Hlen.
    iDestruct "Huntrack" as (d u h) "(Hapi & Hworker & Henv)".
    iPoseProof (wp_PyObject_GC_UnTrack with "Hapi Hworker Henv Hgc") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Htail Hfresh]".
    iExists (push_tls push), t, b. iFrame "Hcurrent Ht Htls Hb". iSplit; first done.
    iIntros "Htls Hb". iApply (release_holes with "Hdec"). iIntros "Hn Hxs".
    iApply (dispose_to_cache _ _ _ _ _ _ _ _ _ _ Hn Hk Hlen
      with "Hpush [$Hint $Htls $Hfield] Hcls Hbucket Hp Hspace Hfresh Htype Hn Hxs").
    iIntros "Hctx Hcls Hbucket Hcached".
    iFrame "Hb Hlater". iIntros "Hb Hlater". by iFrame.
  Qed.
End Drop.
