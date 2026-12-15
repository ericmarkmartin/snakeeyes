From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack PointerArray.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck
  Payload FeatureSizes GCMalloc ListCells ListTake ListResizeFrame ListSlots
  ListSlotUpdate ListReverseCode ListReverseOps ListReverseLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition reverse_body env slice :=
  impl_PyList_Reverse (append_filename env) (append_feature env) (append_size env)
    (append_type env) (append_bad env) slice.

Section Reverse.
  Context `{!refinedcG Σ}.

  Definition reverse_entries env slice api : iProp Σ :=
    (fntbl_entry api (reverse_body env slice) ∗
     fntbl_entry (append_type env) impl_Py_TYPE ∗
     fntbl_entry (append_feature env) impl_PyType_HasFeature ∗
     fntbl_entry (append_size env) impl_Py_SIZE ∗
     fntbl_entry slice impl_reverse_slice)%I.

  Lemma test_list_receiver test get_type a p t flags :
    has_layout_loc a void* -> feature flags (1 ≪ 25) = true ->
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    reads_flag ((a ↦ val_of_loc p ∗ object_type p t) ∗ type_flags t flags)
      (LogicalOr (IntOp i32) (IntOp i32) i32 (is_null_arg a)
        (lacks_feature test get_type 25 a)) false.
  Proof.
    iIntros (Ha Hflag) "#Htype #Hfeat".
    iApply (flag_or _ _ _ false false with "[] []").
    - iIntros "!>" (Φ) "((Ha & Hp) & Hflags) HΦ".
      iPoseProof (field_bounds with "Hp") as "#Hbound".
      iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_test_nonnull with "Hbound"). by iApply ("HΦ" with "[] [$Ha $Hp $Hflags]").
    - iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
        with "Hfeat Hget") as "#Hread".
      iEval (rewrite Hflag) in "Hread". by iApply (flag_negate with "Hread").
  Qed.

  Lemma wps_reverse_exit env slice a m (Φ : val -> iProp Σ) :
    a ↦|void*| -∗ m ↦|void*| -∗ Φ (i2v 0 i32) -∗
    WPs Goto "#2" {{ local_blocks (reverse_body env slice) "v" "self" a m,
      local_post a m Φ }}.
  Proof.
    iIntros "Ha Hm HΦ". iApply wps_goto; first done.
    iNext. iApply wps_return. rewrite /local_post. by iFrame.
  Qed.

  Theorem wp_PyList_Reverse_array env slice api p t flags base xs n :
    feature flags (1 ≪ 25) = true -> n = Z.of_nat (length xs) ->
    reverse_entries env slice api -∗ object_type p t -∗ type_flags t flags -∗
    list_size_cell p n -∗ list_items p base -∗ pointer_array base 1 xs -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ object_type p t ∗
      type_flags t flags ∗ list_size_cell p n ∗ list_items p base ∗
      pointer_array base 1 (rev xs) }}.
  Proof.
    iIntros (Hflag Hn) "(#Hfn & #Htype & #Hfeat & #Hsize & #Hslice)
      Hp Hflags Hn Hitems Harray".
    iApply (wp_one_local "v" "self" with "Hfn"); try done.
    iIntros (a m Ha) "Ha Hm".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm".
    iPoseProof (test_list_receiver _ _ a p t flags Ha Hflag with "Htype Hfeat") as "#Htest".
    wps_bind. iApply ("Htest" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hgetn".
    iPoseProof (read_size_call _ _ _ _ _ Hm with "Hgetn") as "#Hcall".
    wps_bind. iApply wp_left_operand. iApply ("Hcall" with "[$Hm $Hn]").
    iIntros (r Hr) "[Hm Hn]". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ n 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    destruct (decide (1 < length xs)%nat) as [Hlong|Hshort]; last first.
    { rewrite (bool_decide_false (n > 1)); last lia.
      iApply wps_goto; first done. iNext.
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      iApply (wps_reverse_exit with "Ha Hm"). rewrite (slice_short xs ltac:(lia)). by iFrame. }
    rewrite (bool_decide_true (n > 1)); last lia.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    have Hxs : xs ≠ [] by intros ->; simpl in Hlong; lia.
    iPoseProof (pointer_array_bounds _ _ _ Hxs with "Harray") as "#Barray".
    iPoseProof (slice_bound _ (length xs) (length xs) ltac:(lia) with "Barray") as "#Bend".
    iPoseProof (read_local m p Hm) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Hgetitems".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hgetitems" with "[$Hm $Hitems]"). iIntros "[Hm Hitems]".
    iApply wp_left_operand. iApply ("Hcall" with "[$Hm $Hn]"). iIntros (u Hu) "[Hm Hn]".
    iApply wp_right_operand. iApply ("Hgetitems" with "[$Hm $Hitems]"). iIntros "[Hm Hitems]".
    iApply (wp_ptr_offset with "Bend"); [apply val_to_of_loc|by rewrite -Hn|]. iNext.
    iPoseProof (wp_reverse_slice _ _ _ Hxs with "Hslice Harray") as "Hreverse".
    iApply (wp_wand with "Hreverse"). iIntros (v') "[_ Harray]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    iApply (wps_reverse_exit with "Ha Hm"). by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_PyList_Reverse_allocated env slice api p t flags base xs n cap :
    feature flags (1 ≪ 25) = true -> n = Z.of_nat (length xs) ->
    reverse_entries env slice api -∗ object_type p t -∗ type_flags t flags -∗
    list_header p base n cap -∗ list_slots token base xs cap -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ object_type p t ∗
      type_flags t flags ∗ list_header p base n cap ∗ list_slots token base (rev xs) cap }}.
  Proof.
    iIntros (Hflag Hn) "#Hentries Hp Hflags (Hn & Hcap & Hitems) Hslots".
    iDestruct (list_slots_modify with "Hslots") as "[Harray Hclose]".
    iPoseProof (wp_PyList_Reverse_array _ _ _ _ _ _ _ _ _ Hflag Hn
      with "Hentries Hp Hflags Hn Hitems Harray") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & $ & Hn & Hitems & Harray)".
    rewrite /list_header. iFrame. iApply ("Hclose" with "[] Harray"). by rewrite length_rev.
  Qed.
End Reverse.
