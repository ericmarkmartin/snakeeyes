From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Indexed Branch PointerArray.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck
  Payload FeatureSizes IndexedCode IndexBounds IndexFields IndexError IndexRead
  ListCells ListResizeFrame ListSlots ListSlotArray.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* IndexedCode pads over allocated, whereas ListAppendCode uses the
   final word. Both projections have exactly the same item address. *)
Lemma read_write_list_layout p :
  ly_size struct_listobject = ly_size ListAppendCode.struct_listobject ∧
  (p at{struct_listobject}ₗ "ob_item") =
    (p at{ListAppendCode.struct_listobject}ₗ "ob_item").
Proof. done. Qed.

Section Read.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma read_allocated_item a b p base xs cap iv i q :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    val_to_Z iv i64 = Some i -> 0 ≤ i -> xs !! (Z.to_nat i) = Some q ->
    ⊢ reads_ptr (a ↦ val_of_loc p ∗ b ↦ iv ∗ list_items p base ∗ list_slots token base xs cap)
      (list_item_expr a b) q.
  Proof.
    intros Ha Hb Hi Hi0 Hq. iIntros "!>" (Φ) "(Ha & Hb & (#Hp & %Hl & Hbase) & Hslots) HΦ".
    iDestruct (list_slots_readonly with "Hslots") as "[Harray Hclose]".
    iDestruct (pointer_array_cell _ _ _ _ _ Hq with "Harray") as "(%Hslot & Hitem & Hback)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hitem") as "#Hbound".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    rewrite /list_item_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    set table := (!{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
      at{struct_listobject} "ob_item"))%E. wp_bind. subst table.
    set arg := (UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))%E. wp_bind. subst arg.
    iApply ("Hcast" with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member _ _ _ struct_listobject "ob_item" with "Hp");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_ptr_local _ _ _ Hl with "Hbase"). iIntros "Hbase".
    wp_bind. iApply (wp_ptr_offset with "Hbound"); [apply val_to_of_loc|by rewrite Z2Nat.id|]. iNext.
    iApply (wp_ptr_local _ _ _ Hslot with "Hitem"). iIntros "Hitem".
    iPoseProof ("Hback" with "Hitem") as "Harray". rewrite (list_insert_id _ _ _ Hq).
    iPoseProof ("Hclose" with "Harray") as "Hslots".
    iApply ("HΦ" with "[$Ha $Hb $Hslots Hbase]"). by iFrame "Hp Hbase".
  Qed.

  Definition list_get_entries env api : iProp Σ :=
    (fntbl_entry api (borrow_body ListPayload env) ∗ array_checks env ∗
     fntbl_entry (idx_valid env) impl_valid_index)%I.

  (* Unlike a read-only view, this contract returns all write permissions.
     The index is in range, so neither error-reporting helper is required. *)
  Theorem wp_PyList_GetItem_hit env api p t flags base xs n cap iv i q :
    feature flags (1 ≪ 25) = true -> n = Z.of_nat (length xs) ->
    val_to_Z iv i64 = Some i -> 0 ≤ i -> xs !! (Z.to_nat i) = Some q ->
    list_get_entries env api -∗ object_type p t -∗ type_flags t flags -∗
    list_header p base n cap -∗ list_slots token base xs cap -∗
    WP call_index api p iv {{ v, ⌜v = val_of_loc q⌝ ∗ object_type p t ∗ type_flags t flags ∗
      list_header p base n cap ∗ list_slots token base xs cap }}.
  Proof.
    iIntros (Hflag Hn Hi Hi0 Hq) "(#Hfn & (#Htype & #Hfeat & #Hsize) & #Hvalid)
      Hp Hflags (Hn & Hcap & Hitems) Hslots".
    have Hrange : in_range i n = true.
    { rewrite /in_range bool_decide_true; first done. have := lookup_lt_Some _ _ _ Hq. lia. }
    iApply (wp_index_frame _ _ _ _ i with "Hfn"); try done.
    iIntros (a b Ha Hb) "Ha Hb".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeat Hget") as "#Hread".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_right_operand.
    iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    rewrite Hflag in Hv. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hgetn".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hgetn") as "#Hcall".
    iApply ("Hcall" with "[$Ha $Hn]"). iIntros (nv Hnv) "[Ha Hn]".
    iPoseProof (wp_valid_index_nonnegative _ _ Hi0 with "Hvalid") as "#Hcheck".
    iPoseProof ("Hcheck" $! iv nv n with "[] [] []") as "#Htest"; [done|done|by iPureIntro; lia|].
    iApply ("Htest" with "[]"); first done. iIntros (u Hu) "_".
    rewrite Hrange in Hu. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_allocated_item _ _ _ _ _ _ _ _ _ Ha Hb Hi Hi0 Hq) as "#Hitem".
    wps_bind. iApply ("Hitem" with "[$Ha $Hb $Hitems $Hslots]").
    iIntros "(Ha & Hb & Hitems & Hslots)". iApply wps_return.
    iDestruct (forget_index _ _ _ _ _ Ha Hb Hi with "Ha Hb") as "[Ha Hb]".
    rewrite /index_post /list_header. by iFrame.
  Qed.
End Read.
