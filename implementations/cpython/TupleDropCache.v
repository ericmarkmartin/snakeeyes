From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary PointerArray.
From SnakeEyes.CPython Require Import SizeDispatch Payload Increment GCReference GCLinkFields ReserveCells
  GCLinks GCTrackFrame GCTrack GCTrackPublic GCUnlinkSteps GCUnlink ListFreelist
  ReleaseCode RecursionBudget Thread ThreadGet TupleArrayFrame TuplePushFrame TupleFreeCode TupleFreeFrame
  TupleFreeBudget TupleFreeLoop TupleFree TupleReturnCache.

Local Open Scope Z_scope.

Section Return.
  Context `{!refinedcG Σ}.

  Definition small_drop_entries e push :=
    (fntbl_entry (td_self e) (drop_body e) ∗
      fntbl_entry (td_size e) impl_Py_SIZE ∗
      current_entries (td_get e) (push_tls push) ∗
      (∃ dec, fntbl_entry (td_xdec e) (impl_Py_XDECREF dec)) ∗
      push_entries push (td_push e) ∗
      ∃ d u h, tracking_entries false (td_untrack e) d h ∗
        fntbl_entry (tracking_worker d) (untrack_body u h) ∗ unlink_entries u)%I.

  Definition tuple_budget t b :=
    (loc_in_bounds t (ly_size struct__ts) ∗ signed_cell (remaining_address t) b ∗
      pointer_word (later_address t) NULL_loc)%I.

  Lemma release_slots_wand api xs (P Q : iProp Σ) :
    release_slots api xs P -∗ (P -∗ Q) -∗ release_slots api xs Q.
  Proof.
    revert P Q. induction xs as [|x xs IH]; iIntros (P Q) "HP Hk".
    - by iApply "Hk".
    - iApply (IH with "HP"). iIntros "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (_) "HP". by iApply "Hk".
  Qed.

  (* The GC links and cache can change while releasing elements.
     Only the private tuple block and a read share of its static
     class count stay outside the reentrant continuation. *)
  Definition tuple_threads push t interp b :=
    (freelist_context (push_tls push) t interp ∗ tuple_budget t b)%I.

  Definition cache_ready push t interp b n (P : Z -> loc -> iProp Σ) :=
    (∃ k next, ⌜0 ≤ k < 2000⌝ ∗ tuple_threads push t interp b ∗
      tuple_bucket_cells interp n k next ∗ P k next)%I.

  Definition cache_exit push t interp b p n (P : Z -> loc -> iProp Σ) :=
    (∃ k next, ⌜0 ≤ k < 2000⌝ ∗ tuple_threads push t interp b ∗
      tuple_bucket_cells interp n (k+1) p ∗
      cached_tuple_block p (push_base push) n next ∗ P k next)%I.

  Theorem wp_small_tupledealloc e push t interp p xs b succ pred
      (P : Z -> loc -> iProp Σ) :
    let n := Z.of_nat (length xs) in
    1 ≤ n ≤ 20 -> 50 < b ->
    small_drop_entries e push -∗ tuple_threads push t interp b -∗
    low_count (push_base push) (max_int u32) -∗
    insertion Pointer succ pred p -∗ loc_in_bounds p (ly_size struct_tupleobject) -∗
    count_space p -∗ object_type p (push_base push) -∗ var_size p n -∗
    pointer_array (tuple_start p) 1 xs -∗
    (tuple_threads push t interp (b-1) -∗ gc_tail succ pred -∗
      release_slots (td_xdec e) xs (cache_ready push t interp (b-1) n P)) -∗
    WP call_ptr (td_self e) p {{ _,
      low_count (push_base push) (max_int u32) ∗ cache_exit push t interp b p n P }}.
  Proof.
    iIntros (n Hn Hb) "(Hfn & Hsize & #Hcurrent & _ & #Hpush & Huntrack)
      [(#Hint & Htls & Hfield) (#Ht & Hb & Hlater)] Hcls Hgc #Hp Hspace Htype Hn Hslots Hnext".
    have Hxs : xs ≠ [] by intros ->; rewrite /n /= in Hn; lia.
    iApply (wp_tupledealloc _ _ _ _ Hxs with "Hfn Hsize Hp Hn Hslots").
    iDestruct "Huntrack" as (d u h) "(Hapi & Hworker & Henv)".
    iPoseProof (wp_PyObject_GC_UnTrack with "Hapi Hworker Henv Hgc") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Htail Hfresh]".
    iExists (push_tls push), t, b. iFrame "Hcurrent Ht Htls Hb". iSplit; first done.
    iIntros "Htls Hb".
    iApply (release_slots_wand with "(Hnext [$Hint $Htls $Hfield $Ht $Hb $Hlater] Htail)").
    iIntros "(%k & %next & %Hk & [Hctx (_ & Hb & Hlater)] & Hbucket & HP) Hn Hxs".
    iApply (dispose_to_cache _ _ _ _ _ _ _ _ _ _ Hn Hk eq_refl
      with "Hpush Hctx Hcls Hbucket Hp Hspace Hfresh Htype Hn Hxs").
    iIntros "Hctx Hcls Hbucket Hcached".
    iFrame "Hb Hlater". iIntros "Hb Hlater". iFrame "Hcls".
    iExists k, next. iFrame "Hctx Hb Hlater Hbucket Hcached HP Ht". done.
  Qed.
End Return.
