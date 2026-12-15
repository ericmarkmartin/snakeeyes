From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Thread GCNewFrame GCNew GCLinks GCTrackFrame
  GCAllocRaw GCAllocFrame.

Local Open Scope string_scope.

Section Prefix.
  Context `{!refinedcG Σ}.

  Lemma wps_allocate_success a c f t p v R F :
    has_layout_loc (alloc_mem f) void* ->
    alloc_type f ↦|void*| -∗ alloc_basic f ↦|it_layout u64| -∗ word_slot (alloc_prefix f) v 16 -∗
    alloc_size f ↦|it_layout u64| -∗ alloc_result f ↦|void*| -∗
    alloc_thread f ↦|void*| -∗ alloc_mem f ↦ val_of_loc (gc_head p) -∗
    thread_cell (thread_tls c) t -∗ prefix_space p -∗
    (thread_cell (thread_tls c) t -∗ prefix_space p -∗ WP call_ptr (link_gc a) p {{ _, raw_block R p }}) -∗
    WPs Goto "#2" {{ allocator_blocks a c f, allocator_post f (allocator_result R F) }}.
  Proof.
    iIntros (Hm) "Hx Hb [%Hkv Hk] Hs Hp Ht Hm Htls (#Hbound & Hnext & Hprev) Hlink".
    destruct Hkv as [Hk Hv].
    iPoseProof (read_local _ (gc_head p) Hm) as "#Hmem".
    iPoseProof (read_cast with "Hmem") as "#Hcast".
    allocator_jump. wps_bind. iApply wp_right_operand.
    iApply ("Hcast" with "Hm"). iIntros "Hm".
    iApply (wp_ptr_offset _ _ (gc_head p) _ _ 0); [apply val_to_of_loc|done| |].
    { rewrite offset_loc_0. iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iNext. rewrite offset_loc_0.
    iApply (wps_store _ _ _ PtrOp with "Hnext"); first apply val_of_loc_n_length.
    iIntros (Hnext) "Hnext". wps_bind. iApply wp_right_operand.
    iApply ("Hcast" with "Hm"). iIntros "Hm".
    iApply (wp_ptr_offset _ _ (gc_head p) _ _ 1); [apply val_to_of_loc|done| |].
    { iApply (loc_in_bounds_offset with "Hbound"); first done.
      all: destruct (gc_head p); simpl; change (ly_size void*) with 8%nat; lia. }
    iNext. iApply (wps_store _ _ _ PtrOp with "Hprev"); first apply val_of_loc_n_length.
    iIntros (Hprev) "Hprev". wps_bind. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply wp_right_operand. iApply ("Hmem" with "Hm"). iIntros "Hm".
    iApply (wp_ptr_offset _ _ (gc_head p) _ _ 16); [apply val_to_of_loc|done| |].
    { rewrite offset_loc_sz1; last done. iApply (loc_in_bounds_offset with "Hbound"); first done.
      all: destruct (gc_head p); simpl; lia. }
    iNext. rewrite offset_loc_sz1; last done. fold (gc_object (gc_head p)).
    rewrite gc_object_head. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hp". wps_bind. iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
    iPoseProof (forget_pointer _ _ Hnext with "Hnext") as "Hnext".
    iPoseProof (forget_pointer _ _ Hprev with "Hprev") as "Hprev".
    iPoseProof ("Hlink" with "Htls [$Hbound $Hnext $Hprev]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hblock".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
    iFrame "Hx Hb Hk Hs Hp Ht Hm". iRight. iExists p. by iFrame.
  Qed.

  Lemma wps_allocate_failure a c f t R F :
    has_layout_loc (alloc_thread f) void* ->
    alloc_type f ↦|void*| -∗ alloc_basic f ↦|it_layout u64| -∗ alloc_prefix f ↦|it_layout u64| -∗
    alloc_size f ↦|it_layout u64| -∗ alloc_result f ↦|void*| -∗
    alloc_thread f ↦ val_of_loc t -∗ alloc_mem f ↦|void*| -∗
    thread_cell (thread_tls c) t -∗ report_failure a c t F -∗
    WPs Return (Call (Val (report_no_memory a)) [@{expr} use{PtrOp} (Val (alloc_thread f))])
      {{ allocator_blocks a c f, allocator_post f (allocator_result R F) }}.
  Proof.
    iIntros (Ht) "Hx Hb Hk Hs Hp Ht Hm Htls Hfailure".
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iPoseProof ("Hfailure" with "Htls") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Herror". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iFrame "Hx Hb Hk Hs Hp Ht Hm". by iLeft.
  Qed.
End Prefix.
