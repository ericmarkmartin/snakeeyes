From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Indexed Ssize Branch.
From SnakeEyes.CPython Require Import Fields Payload GCMalloc ListAppendCode
  ListCells ListWrite.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record append_symbols := {
  append_filename : loc; append_feature : loc; append_type : loc;
  append_bad : loc; append_take : loc; append_newref : loc; append_inc : loc;
  append_set_item : loc; append_set_size : loc; append_size : loc; append_grow : loc
}.

Definition take_body env :=
  impl__PyList_AppendTakeRef (append_set_item env) (append_set_size env)
    (append_size env) (append_grow env).

Section TakeRef.
  Context `{!refinedcG Σ}.

  Definition take_entries env : iProp Σ :=
    (fntbl_entry (append_take env) (take_body env) ∗
     fntbl_entry (append_size env) impl_Py_SIZE ∗
     fntbl_entry (append_set_item env) impl_PyList_SET_ITEM ∗
     fntbl_entry (append_set_size env) impl_Py_SET_SIZE)%I.

  (* The caller supplies just the writable next slot when one is free.
     Otherwise the complete header is returned to the resizing path. *)
  Definition take_continuation env p q n cap (Φ : val -> iProp Σ) : iProp Σ :=
    if decide (n < cap) then
      (∃ base, list_items p base ∗ (base offset{void*}ₗ n) ↦|void*| ∗
        (list_size_cell p (n+1) -∗ list_capacity p cap -∗ list_items p base -∗
          (base offset{void*}ₗ n) ↦ val_of_loc q -∗ Φ (i2v 0 i32)))%I
    else
      (list_size_cell p n -∗ list_capacity p cap -∗
        WP call_pair (append_grow env) p q {{ Φ }})%I.

  Lemma wp_append_length a v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> val_to_Z v i64 = Some n -> n + 1 ∈ i64 ->
    a ↦ v -∗
    (∀ r, ⌜val_to_Z r i64 = Some (n+1)%Z⌝ -∗ a ↦ v -∗ Φ r) -∗
    WP ((use{IntOp i64} (Val a)) +{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv Hn) "Ha HΦ".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n + 1)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("HΦ" with "[] Ha"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp__PyList_AppendTakeRef env p q n cap Φ :
    take_entries env -∗ list_size_cell p n -∗ list_capacity p cap -∗
    take_continuation env p q n cap Φ -∗
    WP call_pair (append_take env) p q {{ Φ }}.
  Proof.
    iIntros "(#Hfn & #Hsize & #Hset & #Hresize) Hn Hcap HΦ".
    iApply (wp_call (val_of_loc (append_take env)) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|l [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hm & Hl & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ m ↦|it_layout i64| ∗
        l ↦|it_layout i64| ∗ Φ v)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & Hm & Hl & H)". by iFrame. }
      iPoseProof (read_local a p Ha) as "#Harg".
      iPoseProof (read_list_size _ p n with "Hsize") as "#Hget".
      iPoseProof (read_size_call _ _ _ _ _ Ha with "Hget") as "#Hgetn".
      iPoseProof (read_list_number _ _ _ struct_listobject "allocated" cap
        ltac:(by eexists) with "Harg") as "#Hgetcap".
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply ("Hgetn" with "[$Ha $Hn]"). iIntros (nv Hnv) "[Ha Hn]".
      iApply (wps_store _ _ _ (IntOp i64) with "Hl"); first exact (val_to_Z_length _ _ _ Hnv).
      iIntros (Hl) "Hl". wps_bind. iApply ("Hgetcap" with "[$Ha $Hcap]").
      iIntros (cv Hcv) "[Ha Hcap]".
      iApply (wps_store _ _ _ (IntOp i64) with "Hm"); first exact (val_to_Z_length _ _ _ Hcv).
      iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hm Hcv with "Hm"). iIntros "Hm".
      iApply wp_right_operand.
      iApply (wp_int_local _ _ _ _ _ Hl Hnv with "Hl"). iIntros "Hl".
      iApply (wp_int_gt _ _ _ _ _ _ Hcv Hnv). iNext.
      iPoseProof (forget_int _ _ _ _ Hm Hcv with "Hm") as "Hm".
      rewrite /take_continuation. destruct (decide (n < cap)) as [Hspare|Hfull].
      + rewrite bool_decide_true; last lia. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        iDestruct "HΦ" as (base) "(Hitems & Hslot & HΦ)".
        iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
        iPoseProof (read_cast with "Harg") as "#Hcast".
        iPoseProof (read_local b q Hb) as "#Hq".
        iPoseProof (read_cast with "Hq") as "#Hitem".
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply ("Hcast" with "Ha"). iIntros "Ha".
        iApply (wp_int_local _ _ _ _ _ Hl Hnv with "Hl"). iIntros "Hl".
        iApply ("Hitem" with "Hb"). iIntros "Hb".
        iApply (wp_wand with "[Hitems Hslot]").
        { by iApply (wp_PyList_SET_ITEM _ _ _ _ _ _ Hnv with "Hset Hitems Hslot"). }
        iIntros (v) "[Hitems Hslot]".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply ("Hcast" with "Ha"). iIntros "Ha".
        have Hinc : n + 1 ∈ i64.
        { have [? ?] := val_to_Z_in_range _ _ _ Hnv.
          have [? ?] := val_to_Z_in_range _ _ _ Hcv. change (n + 1 ∈ ssize_t). split; lia. }
        iApply (wp_append_length _ _ _ _ Hl Hnv Hinc with "Hl"). iIntros (iv Hi) "Hl".
        iApply (wp_wand with "[Hn]").
        { by iApply (wp_Py_SET_SIZE _ _ _ _ _ Hi with "Hresize Hn"). }
        iIntros (r) "Hn". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        iApply wps_return. iFrame "Hm".
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
        iSplitL "Hl"; first by iApply (forget_int _ _ _ _ Hl Hnv with "Hl").
        by iApply ("HΦ" with "Hn Hcap Hitems Hslot").
      + rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
        iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_wand with "[HΦ Hn Hcap]"); first by iApply ("HΦ" with "Hn Hcap").
        iIntros (v) "HΦ". iApply wps_return. iFrame "Hm HΦ".
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
        by iApply (forget_int _ _ _ _ Hl Hnv with "Hl").
  Qed.
End TakeRef.
