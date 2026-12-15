From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields Increment CountWord GCReference GCHeader InitCode InitFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Headers.
  Context `{!refinedcG Σ}.

  Definition size_space p : iProp Σ :=
    (loc_in_bounds p (ly_size struct_varobject) ∗ (p +ₗ 16) ↦|it_layout i64|)%I.

  Definition size_word p n : iProp Σ :=
    (loc_in_bounds p (ly_size struct_varobject) ∗
     ⌜has_layout_loc (p +ₗ 16) (it_layout i64)⌝ ∗
     ∃ v, ⌜val_to_Z v i64 = Some n⌝ ∗ (p +ₗ 16) ↦ v)%I.

  Lemma wp_Py_SET_SIZE api p v n :
    val_to_Z v i64 = Some n ->
    fntbl_entry api impl_Py_SET_SIZE -∗ size_space p -∗
    WP call_index api p v {{ _, size_word p n }}.
  Proof.
    iIntros (Hv) "Hfn [#Hbounds Hslot]".
    iApply (wp_call (val_of_loc api) [val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ _, (a ↦|void*| ∗ b ↦|it_layout i64| ∗ size_word p n)%I). iSplitL.
      2: { iIntros (r) "(Ha & Hb & Hword)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_get_member _ _ p struct_varobject "ob_size" with "Hbounds");
        [apply val_to_of_loc|by eexists|]. iNext.
      iApply (wps_store _ _ _ (IntOp i64) with "Hslot"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hslot) "Hslot". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iFrame "Ha Hb". iSplit; first done. iSplit; first done. iExists v. by iFrame.
  Qed.

  Definition blank_header p (n : option Z) :=
    (type_space p ∗ count_space p ∗ if n is Some _ then size_space p else emp)%I.

  Definition written_header p h (n : option Z) :=
    (type_word p h ∗ low_count p 1 ∗ upper_half p ∗
      if n is Some k then size_word p k else emp)%I.

  Definition init_entries d (i : item_arg) : iProp Σ :=
    (initialize_entries (header_code d) (init_fixed d) ∗
      if i is Some _ then
        fntbl_entry (init_variable d) (impl__PyObject_InitVar (set_size d) (init_fixed d)) ∗
        fntbl_entry (set_size d) impl_Py_SET_SIZE
      else emp)%I.

  Lemma wp_init_worker d p h i refs :
    has_count i ->
    init_entries d i -∗ blank_header p (item_count i) -∗ low_count h refs -∗
    tracer_disabled (runtime_global (header_code d)) -∗
    WP init_call (init_worker d i) (val_of_loc p) h i {{ _,
      written_header p h (item_count i) ∗ low_count h (incremented refs) ∗
      tracer_disabled (runtime_global (header_code d)) }}.
  Proof.
    iIntros (Hi) "[Hinit Hvar] (Htype & Hcount & Hsize) Hclass Htrace".
    iPoseProof (wp__PyObject_Init_full with "Hinit Htype Hcount Hclass Htrace") as "Hcall".
    destruct i as [[v n]|].
    - iDestruct "Hvar" as "[Hfn Hset]".
      iApply (wp_init_frame "typeobj" _ _ _ p _ _ _ with "Hfn");
        [done|done|done|apply val_to_of_loc|done|].
      iIntros (a b c Ha Hb) "Ha Hb [%Hc Hc]".
      iApply wps_goto; first by rewrite /init_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local _ p Ha) as "#Hread". iPoseProof (read_cast with "Hread") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hcall"). iIntros (u) "(Hword & Hlo & Hhi & Hclass & Htrace)".
      iApply wps_exprs. iApply step_fupd_intro => //. iNext.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
      iPoseProof (wp_Py_SET_SIZE _ _ _ _ Hi with "Hset Hsize") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "Hsize".
      iApply wps_exprs. iApply step_fupd_intro => //. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hc Hi with "Hc") as "Hc". by iFrame.
    - iApply (wp_wand with "Hcall"). iIntros (v) "(Hword & Hlo & Hhi & Hclass & Htrace)". by iFrame.
  Qed.
End Headers.
