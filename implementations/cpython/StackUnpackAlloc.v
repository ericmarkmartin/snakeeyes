From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Stack Branch Ssize.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread TruthOps GCAlloc
  GCAllocRaw MemoryGC ReserveCells PrependMemory StackUnpackFrame StackUnpackSize StackUnpackGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The output is untouched. The original block, including its unused
     first word, remains intact during allocation of the names tuple. *)
  Definition su_allocated dict e t src k slot n (m : nat) Φ :=
    (∀ f base, su_params f t src n k slot -∗ number (su_nkw f) m -∗
      su_max f ↦|it_layout i64| -∗ su_names f ↦|void*| -∗
      pointer_word (su_stack f) base -∗ su_copy_vars f -∗
      pp_ticket token base (n + m) -∗ word_array base (S (n + m)) -∗
      WPs Goto "#2" {{ su_blocks dict e f, su_post f Φ }})%I.

  Lemma wps_su_allocate dict e t src k slot n m Φ :
    su_over n m = false ->
    malloc_api (aligned_ticket token) MemDomain (su_malloc e) -∗
    (su_report e t Φ ∧ su_allocated dict e t src k slot n m Φ) -∗
    su_allocate dict e t src k slot n m Φ.
  Proof.
    intros Hfit. iIntros "#Hmalloc Hcase" (f)
      "(Ht & Ha & Hn & Hk & Ho) Hm (Hmax & Hnames & Hstack & Htmp)".
    su_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_su_bytes _ _ _ _ _ Hfit with "Hn Hm"). iIntros (v Hv) "Hn Hm".
    iAssert (su_params f t src n k slot) with "[Ht Ha Hn Hk Ho]" as "Hparams".
    { by iFrame. }
    iPoseProof (wp_pointer_storage token _ v (n+m) Hv with "Hmalloc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hres".
    iDestruct "Hres" as (s Hptr) "Hres".
    iApply (wp_cast_loc _ _ s); first done. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hstack");
      first exact (val_to_loc_length _ (ex_intro _ _ Hptr)).
    iIntros (Hs) "Hstack". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hs Hptr with "Hstack"). iIntros "Hstack".
    iDestruct "Hres" as "[->|(%Hlive & Hticket & Hheap)]".
    - iApply (wp_is_null _ _ Hptr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hcase" as "[Hreport _]".
      iPoseProof (forget_reference _ _ _ Hs Hptr with "Hstack") as "Hstack".
      iPoseProof (number_layout with "Hm") as "Hm". su_jump.
      by iApply (wps_su_oom with "Hparams [$Hmax $Hm $Hnames $Hstack $Htmp] Hreport").
    - have -> := malloc_live_result _ _ Hptr Hlive.
      iAssert (loc_in_bounds s 0) as "#Hbound".
      { iDestruct "Hheap" as (data) "(_ & _ & Hdata)".
        by iApply (heap_mapsto_loc_in_bounds_0 with "Hdata"). }
      iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct "Hcase" as "[_ Hnext]". su_jump.
      by iApply ("Hnext" with "Hparams Hm Hmax Hnames [$Hstack] Htmp Hticket Hheap").
  Qed.
End Allocation.
