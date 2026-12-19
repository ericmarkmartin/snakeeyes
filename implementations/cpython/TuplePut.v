From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary Stack Branch PointerArray.
From SnakeEyes.CPython Require Import Fields ReserveFields ArrayCopy TupleSlots TupleArrayFrame TupleNewFrame TuplePutCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Put.
  Context `{!refinedcG Σ}.

  (* The inline has no old-item decrement or dynamic bounds check.
     The writable destination is an obligation of the builder. *)
  Lemma wp_PyTuple_SET_ITEM api p iv (i : nat) y :
    val_to_Z iv i64 = Some (Z.of_nat i) ->
    fntbl_entry api impl_PyTuple_SET_ITEM -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    (tuple_start p offset{void*}ₗ i) ↦|void*| -∗
    WP call_three api p iv y {{ _, (tuple_start p offset{void*}ₗ i) ↦ val_of_loc y }}.
  Proof.
    iIntros (Hiv) "Hfn #Hp Hgap".
    iAssert (loc_in_bounds (tuple_start p offset{void*}ₗ i) 0) as "#Hslot".
    { iDestruct "Hgap" as (u _ _) "Hu". by iApply (heap_mapsto_loc_in_bounds_0 with "Hu"). }
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv; val_of_loc y] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hiv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|d [|? ?]]; try discriminate.
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst. inversion Hcx; subst.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Hd _]".
      iExists (λ _, (a ↦|void*| ∗ b ↦|it_layout i64| ∗ c ↦|void*| ∗ d ↦|void*| ∗
        (tuple_start p offset{void*}ₗ i) ↦ val_of_loc y)%I). iSplitL; last first.
      { iIntros (ret) "(Ha & Hb & Hc & Hd & Hitem)". simpl. by iFrame. }
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
      iIntros (Hd) "Hd". wps_bind.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      set vy := val_of_loc y. wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hb Hiv with "Hb"). iIntros "Hb".
      iApply wp_right_operand. iPoseProof (read_local _ p Hd) as "#Hptr".
      iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
        with "Hp Hptr") as "#Hbase".
      iApply ("Hbase" with "Hd"). iIntros "Hd".
      iApply (wp_ptr_offset with "Hslot"); [apply val_to_of_loc|done|]. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hgap"); first apply val_of_loc_n_length.
      iIntros "_ Hitem". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hiv with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd". by iFrame.
  Qed.

  Lemma wp_tuple_fill api p iv n prefix y :
    val_to_Z iv i64 = Some (Z.of_nat (length prefix)) -> (length prefix < n)%nat ->
    fntbl_entry api impl_PyTuple_SET_ITEM -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    inline_prefix (tuple_start p) n prefix -∗
    WP call_three api p iv y {{ _, inline_prefix (tuple_start p) n (prefix ++ [y]) }}.
  Proof.
    iIntros (Hv Hroom) "Hfn #Hp Hprefix".
    iDestruct (inline_destination _ n prefix y ltac:(lia) with "Hprefix") as "[Hgap Hclose]".
    iPoseProof (wp_PyTuple_SET_ITEM _ _ _ _ _ Hv with "Hfn Hp Hgap") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hslot". by iApply "Hclose".
  Qed.

  Lemma tuple_begin_fill p n :
    tuple_cleared p (Z.of_nat n) -∗ inline_prefix (tuple_start p) n [].
  Proof.
    rewrite /tuple_cleared Nat2Z.id -inline_start.
    generalize (tuple_start p) as base. induction n as [|n IH]; iIntros (base) "H"; first done.
    iDestruct "H" as "(%Hbase & Hslot & Hrest)".
    iSplitL "Hslot"; first by iApply (forget_pointer with "Hslot").
    by iApply (IH with "Hrest").
  Qed.
End Put.
