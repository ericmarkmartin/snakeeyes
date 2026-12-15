From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread GCNewFrame GCNew GCLinks GCTrackFrame
  GCInterpreter GCAllocCode GCAllocRaw GCMalloc GCAllocFrame GCAllocPrefix.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma allocator_thread_body tls :
  impl__PyThreadState_GET tls = GCTrackCode.impl__PyThreadState_GET tls.
Proof. done. Qed.

(* val_to_loc also accepts a zero byte sequence for NULL. A live
   block has a unique representation in the memory semantics. *)
Lemma malloc_live_result r p :
  val_to_loc r = Some p -> p ≠ NULL_loc -> r = val_of_loc p.
Proof.
  rewrite /val_to_loc /val_to_loc_n /val_of_loc.
  destruct r as [|[b q|l i|] tail]; try discriminate.
  - case_bool_decide; congruence.
  - case_bool_decide; [by intros [= <-]|discriminate].
Qed.

Section Allocation.
  Context `{!refinedcG Σ}.

  Lemma wps_request_memory a c f t tp n u v R F :
    ¬ n > max_int i64 - 16 ->
    has_layout_loc (alloc_type f) void* -> has_layout_loc (alloc_thread f) void* ->
    alloc_type f ↦ val_of_loc tp -∗ word_slot (alloc_basic f) u n -∗ word_slot (alloc_prefix f) v 16 -∗
    alloc_size f ↦|it_layout u64| -∗ alloc_result f ↦|void*| -∗
    alloc_thread f ↦ val_of_loc t -∗ alloc_mem f ↦|void*| -∗
    fntbl_entry (malloc_type a) (impl__PyObject_MallocWithType (object_malloc a)) -∗
    thread_cell (thread_tls c) t -∗ allocator_service a c t n R F -∗
    WPs Goto "#1" {{ allocator_blocks a c f, allocator_post f (allocator_result R F) }}.
  Proof.
    iIntros (Hsmall Hx Ht) "Hx [%Hbu Hb] [%Hkv Hk] Hs Hp Ht Hm Hmalloc Htls Hservice".
    destruct Hbu as [Hb Hu]. destruct Hkv as [Hk Hv].
    have Hsum : (16 + n) ∈ u64.
    { have Hrange := val_to_Z_in_range _ _ _ Hu.
      change (0 ≤ n ≤ 18446744073709551615) in Hrange.
      change (max_int i64) with 9223372036854775807 in Hsmall.
      change (0 ≤ 16 + n ≤ 18446744073709551615). lia. }
    allocator_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hb"). iIntros "Hb".
    iApply (wp_int_arithop _ _ _ _ 16 n (16 + n)); [done|done|done|done|].
    iIntros (size Hsize). iNext.
    have Hsize' := val_to_of_Z _ _ _ _ Hsize.
    iApply (wps_store _ _ _ (IntOp u64) with "Hs"); first exact (val_to_Z_length _ _ _ Hsize').
    iIntros (Hs) "Hs". wps_bind. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_int_local _ _ _ _ _ Hs Hsize' with "Hs"). iIntros "Hs".
    iEval (rewrite /allocator_service decide_False; last done) in "Hservice".
    iPoseProof ("Hservice" $! size with "[]") as "Hraw"; first done.
    iPoseProof (wp__PyObject_MallocWithType _ _ tp _ _ _ Hsize' with "Hmalloc Hraw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult". iDestruct "Hresult" as (mem Hr) "Heffect".
    iApply (wp_cast_loc _ _ mem); first done. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hm");
      first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hm Hr with "Hm"). iIntros "Hm".
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    iPoseProof (forget_int _ _ _ _ Hb Hu with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hs Hsize' with "Hs") as "Hs".
    iDestruct "Heffect" as "[[-> Hfailure]|Hsuccess]".
    - iApply (wp_is_null _ _ Hr).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. allocator_jump.
      iPoseProof (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
      iPoseProof (forget_reference _ _ _ Hm Hr with "Hm") as "Hm".
      by iApply (wps_allocate_failure _ _ _ _ _ _ Ht with "Hx Hb Hk Hs Hp Ht Hm Htls Hfailure").
    - iDestruct "Hsuccess" as (p) "(-> & Hprefix & Hlink)".
      iAssert (loc_in_bounds (gc_head p) 0) as "#Hbound".
      { iDestruct "Hprefix" as "[#Hbound _]". iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iDestruct (loc_in_bounds_has_alloc_id with "Hbound") as %[id Hid].
      have Hnz : gc_head p ≠ NULL_loc by intros H; rewrite H in Hid; discriminate.
      have -> := malloc_live_result _ _ Hr Hnz.
      iApply (wp_test_nonnull with "Hbound").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. allocator_jump.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      by iApply (wps_allocate_success _ _ _ _ _ v _ _ Hm
        with "Hx Hb [$Hk] Hs Hp Ht Hm Htls Hprefix Hlink").
  Qed.

  (* The overflow exit occurs before the allocation call. A NULL raw
     result takes the other error exit, and both report on the same
     current thread that was read at entry. *)
  Theorem wp_gc_alloc a c g tp t n R F :
    allocator_entries a c g -∗ thread_cell (thread_tls c) t -∗
    allocator_service a c t n R F -∗ gc_allocator g tp n R F.
  Proof.
    iIntros "(Hapi & Hmalloc & Hget) Htls Hservice" (u v Hu Hv).
    iEval (rewrite allocator_thread_body) in "Hget".
    iPoseProof (gc_thread_get _ _ t with "Hget") as "#Hthread".
    iApply (wp_allocator_frame _ _ _ _ _ _ _ (allocator_result R F) Hu Hv with "Hapi").
    iIntros (f Hx) "Hx [%Hbu Hb] [%Hkv Hk] Hs Hp Ht Hm".
    destruct Hbu as [Hb _]. destruct Hkv as [Hk _].
    allocator_jump. iApply (wps_get_thread _ _ _ tt None with "Hthread Htls Ht").
    iIntros (Ht) "Ht Htls". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hb"). iIntros "Hb". iApply wp_right_operand.
    iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 16 (max_int i64 - 16)); [done|done|done|done|].
    iIntros (limit Hlimit). iNext. iApply (wp_int_gt _ _ _ n (max_int i64 - 16));
      [done|by eapply val_to_of_Z|]. iNext.
    destruct (decide (n > max_int i64 - 16)) as [Hlarge|Hsmall].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      allocator_jump. iEval (rewrite /allocator_service decide_True; last done) in "Hservice".
      iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
      iPoseProof (forget_int _ _ _ _ Hb Hu with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
      by iApply (wps_allocate_failure _ _ _ _ _ _ Ht with "Hx Hb Hk Hs Hp Ht Hm Htls Hservice").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      allocator_jump. by iApply (wps_request_memory _ _ _ _ _ _ u v _ _ Hsmall Hx Ht
        with "Hx [$Hb] [$Hk] Hs Hp Ht Hm Hmalloc Htls Hservice").
  Qed.
End Allocation.
