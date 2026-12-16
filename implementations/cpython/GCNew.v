From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch BufferMethods Increment ReferenceCounts
  CountWord GCNewCode GCReference GCHeader GCType GCNewFrame.

Local Open Scope string_scope.

Section New.
  Context `{!refinedcG Σ}.
  Implicit Types (R : loc -> iProp Σ) (failure : iProp Σ).

  Definition gc_type_data e t flags n : iProp Σ :=
    (collector_flags t flags ∗ basic_size t n ∗ low_count t (max_int u32) ∗
     tracer_disabled (runtime_global (initialize_env e)))%I.

  Definition raw_block R (p : loc) : iProp Σ :=
    (⌜p.2 ≠ 0⌝ ∗ type_space p ∗ count_space p ∗ R p)%I.

  Definition gc_allocator e (t : loc) n R failure : iProp Σ :=
    (∀ u v, ⌜val_to_Z u u64 = Some n⌝ -∗ ⌜val_to_Z v u64 = Some 16⌝ -∗
      WP Call (Val (allocate_gc e)) [Val t;Val u;Val v]
       {{ r, (⌜r = val_of_loc NULL_loc⌝ ∗ failure) ∨ ∃ p, ⌜r = val_of_loc p⌝ ∗ raw_block R p }})%I.

  Definition allocated_block_with (header : loc -> loc -> iProp Σ) t R (p : loc) : iProp Σ :=
    (⌜p.2 ≠ 0⌝ ∗ header p t ∗ low_count p 1 ∗ upper_half p ∗ R p)%I.

  Definition gc_new_result_with header e t flags n R failure r : iProp Σ :=
    (gc_type_data e t flags n ∗
      ((⌜r = val_of_loc NULL_loc⌝ ∗ failure) ∨ ∃ p, ⌜r = val_of_loc p⌝ ∗ allocated_block_with header t R p))%I.

  Definition allocated_block := allocated_block_with object_type.
  Definition gc_new_result := gc_new_result_with object_type.

  Lemma wps_initialize_full e f t flags n R failure p :
    has_layout_loc (type_slot f) void* -> has_layout_loc (result_slot f) void* ->
    type_slot f ↦ val_of_loc t -∗ result_slot f ↦ val_of_loc p -∗
    size_slot f ↦|it_layout u64| -∗ prefix_slot f ↦|it_layout u64| -∗
    initialize_entries (initialize_env e) (initialize e) -∗
    gc_type_data e t flags n -∗ raw_block R p -∗
    WPs Goto "#2" {{ gc_new_blocks e f, gc_new_post f (gc_new_result_with type_word e t flags n R failure) }}.
  Proof.
    iIntros (Ha Ho) "Ha Ho Hs Hp Hinit (Hflags & Hsize & Hsat & Htrace)
      (%Hnz & Htype & Hcount & HR)".
    gc_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp__PyObject_Init_full with "Hinit Htype Hcount Hsat Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Htype & Hlo & Hhi & Hsat & Htrace)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Ho with "Ho") as "Ho".
    iEval (rewrite (proj2 (saturation_sticky 0))) in "Hsat".
    iFrame "Ha Hs Hp Ho Hflags Hsize Hsat Htrace". iRight. iExists p. by iFrame.
  Qed.

  (* The raw allocator receives the two sizes computed from the actual
     type fields. On failure it can report its own exception resource.
     The caller keeps the remaining bytes and the entire GC prefix in R. *)
  Theorem wp__PyObject_GC_New_full e api t flags n R failure :
    plain_gc_flags flags -> n ∈ u64 ->
    gc_new_entries e api -∗ gc_type_data e t flags n -∗ gc_allocator e t n R failure -∗
    WP call_ptr api t {{ gc_new_result_with type_word e t flags n R failure }}.
  Proof.
    iIntros (Hplain Hn) "Hcode (Hflags & Hbasic & Hsat & Htrace) Halloc".
    iApply (wp_gc_dimensions _ _ _ _ _ _ Hplain Hn with "Hcode Hflags Hbasic").
    iIntros (f u v Ha) "Ha [%Hsize Hs] [%Hprefix Hp] Ho Hinit Hflags Hbasic".
    destruct Hsize as [Hs Hu]. destruct Hprefix as [Hp Hv].
    gc_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hs Hu with "Hs"). iIntros "Hs".
    iApply (wp_int_local _ _ _ _ _ Hp Hv with "Hp"). iIntros "Hp".
    iPoseProof (forget_int _ _ _ _ Hs Hu with "Hs") as "Hs".
    iPoseProof (forget_int _ _ _ _ Hp Hv with "Hp") as "Hp".
    iPoseProof ("Halloc" $! u v with "[] []") as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "[[-> Herr]|Hblock]".
    - iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
      iIntros (Ho) "Ho". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      gc_new_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Ho with "Ho") as "Ho".
      iFrame "Ha Hs Hp Ho Hflags Hbasic Hsat Htrace". iLeft. by iFrame.
    - iDestruct "Hblock" as (p) "[-> Hblock]".
      iAssert (loc_in_bounds p 0) as "#Hb".
      { iDestruct "Hblock" as "(_ & [#Hb _] & _)". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
      iIntros (Ho) "Ho". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply (wp_test_nonnull with "Hb"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      gc_new_jump.
      by iApply (wps_initialize_full _ _ _ _ _ _ _ _ Ha Ho with
        "Ha Ho Hs Hp Hinit [$Hflags $Hbasic $Hsat $Htrace] Hblock").
  Qed.

  (* Read-only clients can forget the exact type-word permission.
     Clients which will free the allocation keep the stronger result. *)
  Theorem wp__PyObject_GC_New e api t flags n R failure :
    plain_gc_flags flags -> n ∈ u64 ->
    gc_new_entries e api -∗ gc_type_data e t flags n -∗ gc_allocator e t n R failure -∗
    WP call_ptr api t {{ gc_new_result e t flags n R failure }}.
  Proof.
    iIntros (Hplain Hn) "Hcode Hdata Halloc".
    iPoseProof (wp__PyObject_GC_New_full _ _ _ _ _ _ _ Hplain Hn
      with "Hcode Hdata Halloc") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hdata [Hfail|Hok]]".
    - iFrame "Hdata". by iLeft.
    - iFrame "Hdata". iRight. iDestruct "Hok" as (p) "(-> & %Hnz & Htype & Hrest)".
      iExists p. iFrame "Hrest". iSplit; first done. iSplit; first done.
      by iApply (type_word_borrow with "Htype").
  Qed.
End New.
