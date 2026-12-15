From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Output Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe MemoryLimit Payload ListCells
  ListRepeatSlot IndexedFrame ListRepeatCode ListRepeatChecks ReserveCells ListRepeatFrame
  ListRepeatGuard MemoryGC ListSlots ListGrowthRound ListResizeFrame ListResizeTarget
  ListResize ListReallocApi.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Resize.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition repeat_populate l p len n Φ :=
    (∀ f, pointer_word (rr_self f) p -∗ number (rr_count f) n -∗
      number (rr_input f) len -∗ number (rr_output f) (len*n) -∗
      rr_items f ↦|void*| -∗ rr_index f ↦|it_layout i64| -∗
      WPs Goto "#4" {{ repetition_blocks l f, repetition_post l f p Φ }})%I.

  (* Only a successful resize proceeds to retain and copy. Both ways of
     failing return the untouched header and the entire original block. *)
  Lemma repeat_resize_from_memory env r l p base cap (xs : list loc) n (R S : iProp Σ) Φ :
    let len := Z.of_nat (length xs) in
    let after := resize_capacity len (len*n) cap in
    rl_resize l = resize_api r -> 1 < n -> 0 < len*n ≤ max_int i64 ->
    resize_entries env r -∗ realloc_api (aligned_ticket token) MemDomain (resize_realloc r) -∗
    list_header p base len cap -∗ list_slots token base xs cap -∗
    (resize_report r R ∧ S) -∗
    ((R -∗ list_header p base len cap -∗ list_slots token base xs cap -∗
        Φ (val_of_loc NULL_loc)) ∧
     (∀ fresh, S -∗ list_header p fresh (len*n) after -∗ list_slots token fresh xs after -∗
        repeat_populate l p len n Φ)) -∗
    repeat_growth l p len n Φ.
  Proof.
    intros len after Hapi Hn Hfit.
    iIntros "Hresize Hmem Hheader Hslots Hcase Hnext".
    iDestruct (list_slots_fit with "Hslots") as %Hcap.
    have Hroom : Z.of_nat (length xs) ≤ len*n by unfold len; nia.
    iPoseProof (resize_choice_from_memory token r base len (len*n) cap xs R S Hroom Hfit
      with "Hmem Hslots Hcase") as "Hrequest".
    iIntros (f) "(Ha & Hb & Hi & Ho & Hit & Hj)".
    iDestruct "Hi" as (iv [Hi Hiv]) "Hi". iDestruct "Hb" as (bv [Hb Hbv]) "Hb".
    repetition_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hiv with "Hi"). iIntros "Hi".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hbv with "Hb"). iIntros "Hb".
    iApply (wp_int_arithop _ _ _ _ len n (len*n)); [done|done|done| |].
    { change (0 < len*n ≤ 2^63-1) in Hfit. change (-2^63 ≤ len*n ≤ 2^63-1). lia. }
    iIntros (out Hout). iNext. have Hv := val_to_of_Z _ _ _ _ Hout.
    iApply (wps_store _ _ _ (IntOp i64) with "Ho"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Ho) "Ho".
    iDestruct "Ha" as "[%Ha Ha]".
    wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Ho Hv with "Ho"). iIntros "Ho".
    iPoseProof (wp_list_resize_positive env r p base len (len*n) cap out _ _ Hv Hfit
      ltac:(unfold len; lia) ltac:(lia) with "Hresize Hheader Hrequest") as "Hcall".
    rewrite Hapi. iApply (wp_wand with "Hcall"). iIntros (ret) "Hresult".
    iDestruct "Hresult" as "[(-> & Hheader & Hslots & HR)|[-> Hfresh]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. repetition_jump.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ho Hv with "Ho") as "Ho".
      iApply (repetition_close _ _ _ len n with "[Ha Hb Hi Ho Hit Hj]").
      { iFrame "Ho Hit Hj Ha". iSplit; first done.
        iSplitL "Hb"; [iExists bv|iExists iv]; by iFrame. }
      iLeft. iSplit; first done. iDestruct "Hnext" as "[Hnext _]".
      by iApply ("Hnext" with "HR Hheader Hslots").
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. repetition_jump.
      iDestruct "Hfresh" as (fresh) "(Hheader & Hslots & HS)". iDestruct "Hnext" as "[_ Hnext]".
      iApply ("Hnext" with "HS Hheader Hslots [$Ha] [Hb] [Hi] [Ho] Hit Hj"); first done.
      + iExists bv. by iFrame.
      + iExists iv. by iFrame.
      + iExists out. by iFrame.
  Qed.
End Resize.
