From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import SequenceCheck GCType GCLinks GCTrackFrame GCTrack
  GCObserveBits GCControlState GCUnlinkSteps GCUnlink GCDeleteFrame GCDeleteCount
  GCDelete GCDeleteBlock.

Local Open Scope Z_scope.

Section Delete.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : control_env.
  Variable d : delete_env.
  Variable api t interp : loc.

  Lemma free_teardown p ty flags next prev :
    feature flags 16384 = true ->
    free_api token ObjectDomain (object_free d) -∗ teardown token p flags -∗ delete_type p ty -∗
    link_cell (gc_head p) NextLink next -∗ link_cell (gc_head p) PreviousLink prev -∗
    WP call_ptr (object_free d) (storage_base p flags) {{ _, emp }}.
  Proof.
    iIntros (Hgc) "Hfree Hblock Htype Hnext Hprev".
    iDestruct (reclaim _ _ _ _ _ _ Hgc with "Hblock Htype Hnext Hprev") as (data) "Hblock".
    by iApply (wp_free_block with "Hfree Hblock").
  Qed.

  (* Public deletion, including managed types and finalized objects. *)
  Theorem wp_PyObject_GC_Del n p ty flags prev :
    feature flags 16384 = true ->
    delete_entries e d api -∗ free_api token ObjectDomain (object_free d) -∗
    gc_context e t interp -∗ allocation_count interp n -∗
    delete_type p ty -∗ collector_flags ty flags -∗ teardown token p flags -∗
    link_cell (gc_head p) NextLink (Numeric 0) -∗ link_cell (gc_head p) PreviousLink prev -∗
    WP call_ptr api p {{ _, gc_context e t interp ∗ allocation_count interp (after_delete n) ∗
      collector_flags ty flags }}.
  Proof.
    iIntros (Hgc) "Hapi Hfree Hctx Hcount Htype Hflags Hblock Hnext Hprev".
    iAssert (loc_in_bounds (storage_base p flags) 0) as "#Hb";
      first by iApply (teardown_bounds with "Hblock").
    iPoseProof (wp_delete _ _ _ _ _ _ _ _ _ (Numeric 0) (bit_cell IsTracked p (Numeric 0)) emp%I
      with "Hapi Hctx Hcount Hb Htype Hflags Hnext [] [Hfree Hblock Hprev]") as "Hcall".
    - by iIntros "Hnext".
    - iIntros "Htype Hnext".
      by iApply (free_teardown _ _ _ (Numeric 0) _ Hgc with "Hfree Hblock Htype Hnext Hprev").
    - iApply (wp_wand with "Hcall"). by iIntros (v) "($ & $ & $ & _)".
  Qed.

  (* CPython also has a defensive branch for a still-linked object.
     This is an implementation fact. The client contract requires an
     untracked object and never grants this permission to callers. *)
  Theorem wp_delete_linked u n p ty flags succ pred :
    feature flags 16384 = true ->
    delete_entries e d api -∗ free_api token ObjectDomain (object_free d) -∗
    fntbl_entry (list_remove d) (remove_body u) -∗ unlink_entries u -∗
    gc_context e t interp -∗ allocation_count interp n -∗
    delete_type p ty -∗ collector_flags ty flags -∗ teardown token p flags -∗
    insertion Pointer succ pred p -∗
    WP call_ptr api p {{ _, gc_context e t interp ∗ allocation_count interp (after_delete n) ∗
      collector_flags ty flags ∗ gc_tail succ pred }}.
  Proof.
    iIntros (Hgc) "Hapi Hfree Hremove Henv Hctx Hcount Htype Hflags Hblock
      ([Hsucc Hnext] & Hpred & Hprev)".
    iAssert (loc_in_bounds (storage_base p flags) 0) as "#Hb";
      first by iApply (teardown_bounds with "Hblock").
    iAssert (loc_in_bounds succ 16) as "#Hs"; first by iDestruct "Hsucc" as "[$ _]".
    iDestruct (loc_in_bounds_ptr_in_range with "Hs") as %[Hmin _].
    change (1 ≤ succ.2) in Hmin.
    have Hlinked : bit_value IsTracked (Pointer succ) = true.
    { change (bool_decide (succ.2 ≠ 0) = true). apply bool_decide_eq_true. lia. }
    iApply (wp_delete _ _ _ _ _ _ _ _ _ (Pointer succ) (gc_tail succ pred ∗ removed p pred)%I
      with "Hapi Hctx Hcount Hb Htype Hflags Hnext [Hremove Henv Hsucc Hpred Hprev]").
    - iIntros "Hnext". rewrite /removal Hlinked.
      iApply (wp_gc_list_remove with "Hremove Henv"). by iFrame.
    - iIntros "Htype [Htail [Hnext Hprev]]".
      iPoseProof (free_teardown _ _ _ _ _ Hgc with "Hfree Hblock Htype Hnext Hprev") as "Hcall".
      iApply (wp_wand with "Hcall"). by iIntros (v) "_".
  Qed.
End Delete.
