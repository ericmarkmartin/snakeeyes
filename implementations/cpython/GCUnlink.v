From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import GCLinks GCTrackFrame GCTrack GCObserveBits
  GCTrackPublic GCUnlinkCode GCUnlinkSteps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Unlink.
  Context `{!refinedcG Σ}.

  Lemma wp_gc_list_remove e api p succ pred :
    fntbl_entry api (remove_body e) -∗ unlink_entries e -∗ insertion Pointer succ pred p -∗
    WP call_ptr api (gc_head p) {{ _, gc_tail succ pred ∗ removed p pred }}.
  Proof.
    iIntros "Hapi Henv Hinserted".
    iApply (wp_call (val_of_loc api) [val_of_loc (gc_head p)] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|l [|r [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hl & Hr & _)".
      iExists (λ _, (a ↦|void*| ∗ l ↦|void*| ∗ r ↦|void*| ∗ gc_tail succ pred ∗ removed p pred)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hl & Hr & H)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply (wps_detach _ _ _ _ _ _ _ (Return VOID) _ _ Ha with "Henv Hinserted Ha Hl Hr").
      iIntros "Ha Hl Hr Htail Hremoved". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp__PyObject_GC_UNTRACK e as_gc api p succ pred :
    fntbl_entry api (untrack_body e as_gc) -∗ fntbl_entry as_gc impl__Py_AS_GC -∗
    unlink_entries e -∗ insertion Pointer succ pred p -∗
    WP call_ptr api p {{ _, gc_tail succ pred ∗ gc_fresh p }}.
  Proof.
    iIntros "Hapi Hhead Henv Hinserted".
    iAssert (loc_in_bounds (gc_head p) 16) as "#Hb".
    { by iDestruct "Hinserted" as "([_ [$ _]] & _)". }
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|g [|l [|r [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hg & Hl & Hr & _)".
      iExists (λ _, (a ↦|void*| ∗ g ↦|void*| ∗ l ↦|void*| ∗ r ↦|void*| ∗
        gc_tail succ pred ∗ gc_fresh p)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hg & Hl & Hr & H)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp__Py_AS_GC with "Hhead Hb") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v ->).
      iApply (wps_store _ _ _ PtrOp with "Hg"); first apply val_of_loc_n_length.
      iIntros (Hg) "Hg".
      iApply (wps_detach _ _ _ _ _ _ _ (untrack_finish g) _ _ Hg with "Henv Hinserted Hg Hl Hr").
      iIntros "Hg Hl Hr Htail Hremoved".
      iApply (wps_untrack_finish _ _ _ _ _ _ Hg with "Hg Htail Hremoved").
      iIntros "Hg Htail Hfresh".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_PyObject_GC_UnTrack api d e as_gc p succ pred :
    tracking_entries false api d as_gc -∗
    fntbl_entry (tracking_worker d) (untrack_body e as_gc) -∗ unlink_entries e -∗
    insertion Pointer succ pred p -∗
    WP call_ptr api p {{ _, gc_tail succ pred ∗ gc_fresh p }}.
  Proof.
    iIntros "#Hapi Hworker Henv ([Hsucc Hforw] & Hpred & Hback)".
    iPoseProof "Hapi" as "(_ & _ & #Hhead)".
    iAssert (loc_in_bounds succ 16) as "#Hb"; first by iDestruct "Hsucc" as "[$ _]".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    change (1 ≤ succ.2) in Hmin.
    have Htracked : bit_value IsTracked (Pointer succ) = true.
    { change (bool_decide (succ.2 ≠ 0) = true). apply bool_decide_eq_true. lia. }
    iApply (wp_tracking _ _ _ _ _ (Pointer succ) _ with "Hapi Hforw"); first done.
    iIntros "Hforw". rewrite Htracked.
    iApply (wp__PyObject_GC_UNTRACK with "Hworker Hhead Henv"). by iFrame.
  Qed.
End Unlink.
