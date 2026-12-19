From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Stack Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread TruthOps GCAlloc MemoryGC
  PrependFrame PrependCopy PrependInvoke PrependFill Prepend PrependAllocate PrependMemory.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Large.
  Context `{!refinedcG Σ}.

  (* Allocation fails before any call to the supplied callable. The
     original tuple is available to the error service, which can
     install the pending exception and restore its other loans. *)
  Definition pp_report e a q xs (Φ : val -> iProp Σ) :=
    (pp_tuple a q xs -∗
     WP Call (Val (pp_no_memory e)) [] {{ _, Φ (val_of_loc NULL_loc) }})%I.

  Lemma wps_pp_large token e t p x a k q xs Φ :
    pp_fits (length xs) ->
    malloc_api (aligned_ticket token) MemDomain (pp_alloc e) -∗
    free_api token MemDomain (pp_free e) -∗
    (pp_report e a q xs Φ ∧ pp_target e t p x a k q xs Φ) -∗
    pp_large e t p x a k q xs Φ.
  Proof.
    intros Hfit. have [Hcount Hbytes] := pp_sum _ Hfit.
    iIntros "#Halloc #Hfree Hcase" (f v Hl Hv) "#Hcopy Hparams Hr Hstack Hn Htuple Hsmall".
    pose proof Hl as (Ht & Hp & Hx & Ha & Hk & _ & Hn & _ & _).
    pp_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_pp_bytes _ _ _ _ Hn Hv Hfit with "Hn"). iIntros (bytes Hlen) "Hn".
    iPoseProof (wp_pp_storage token e bytes (length xs) Hlen with "Halloc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hres".
    iDestruct "Hres" as (s Hptr) "Hres".
    iApply (wps_store _ _ _ PtrOp with "Hstack");
      first exact (val_to_loc_length _ (ex_intro _ _ Hptr)).
    iIntros (Hs) "Hstack". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hs Hptr with "Hstack"). iIntros "Hstack".
    iDestruct "Hres" as "[->|(%Hlive & Hticket & Hheap)]".
    - iApply (wp_is_null _ _ Hptr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hcase" as "[Hreport _]".
      pp_jump. wps_bind. iApply (wp_wand with "(Hreport Htuple)"). iIntros (ignored) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. iDestruct "Hparams" as "(Ht & Hp & Hx & Ha & Hk)".
      iPoseProof (forget_reference _ _ _ Hs Hptr with "Hstack") as "Hstack".
      iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
      by iFrame.
    - have -> := malloc_live_result _ _ Hptr Hlive.
      iAssert (loc_in_bounds s 0) as "#Hbound".
      { iDestruct "Hheap" as (data) "(_ & _ & Hdata)".
        by iApply (heap_mapsto_loc_in_bounds_0 with "Hdata"). }
      iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      pp_jump. iDestruct "Hcase" as "[_ Htarget]".
      iApply (wps_pp_fill e f t p x a k q xs s v (length xs) Φ Φ Hl Hv Hcount Hbytes
        ltac:(lia) with "Hcopy Hparams Hr Hstack Hn Htuple Hheap Htarget [Hticket Hsmall]").
      iIntros (out) "Hheap Hout". by iApply (pp_free_heap with "Hfree Hticket Hheap Hsmall Hout").
  Qed.
End Large.
