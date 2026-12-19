From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary PointerArray.
From SnakeEyes.CPython Require Import SizeDispatch Payload Increment GCReference GCLinkFields ReserveCells
  GCLinks GCTrackFrame GCTrack GCTrackPublic GCUnlinkSteps GCUnlink ListFreelist
  ReleaseCode RecursionBudget Thread ThreadGet TupleArrayFrame TupleNewFrame TuplePushFrame
  TupleFreeCode TupleFreeFrame TupleFreeBudget TupleFreeRead TupleFreeLoop TupleFree
  TupleReturnCache.
From SnakeEyes.CPython Require Export TupleDropCache.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition vacant_drop_entries e push := small_drop_entries e push.
  Definition drop_budget t b := tuple_budget t b.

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
    iIntros (Hn Hk Hb) "#Hentries Hctx Hbudget Hcls Hbucket Hgc #Hp Hspace Htype Hn Hslots".
    have Hlen : Z.of_nat (length (repeat NULL_loc (Z.to_nat n))) = n.
    { rewrite repeat_length. lia. }
    iPoseProof (wp_small_tupledealloc e push t interp p (repeat NULL_loc (Z.to_nat n))
      b succ pred (λ after head, (⌜after = k ∧ head = next⌝ ∗ gc_tail succ pred)%I)
      ltac:(by rewrite Hlen) Hb with
      "Hentries [$Hctx $Hbudget] Hcls Hgc Hp Hspace Htype [Hn] Hslots [Hbucket]") as "Hrun".
    - by rewrite Hlen.
    - iIntros "Hctx Htail". iDestruct "Hentries" as "(_ & _ & _ & (%dec & #Hdec) & _)".
      iApply (release_holes with "Hdec"). rewrite Hlen.
      iExists k, next. by iFrame.
    - iApply (wp_wand with "Hrun"). iIntros (v) "[Hcls Hout]". iEval (rewrite Hlen) in "Hout".
      iDestruct "Hout" as (after head _) "([Hctx Hbudget] & Hbucket & Hcached & %Heq & Htail)".
      destruct Heq as [-> ->]. by iFrame.
  Qed.
End Drop.
