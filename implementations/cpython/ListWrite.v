From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Ssize.
From SnakeEyes.CPython Require Import Fields ListAppendCode ListCells.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section ListWrite.
  Context `{!refinedcG Σ}.

  Lemma wp_Py_SET_SIZE api p n iv i :
    val_to_Z iv i64 = Some i ->
    fntbl_entry api impl_Py_SET_SIZE -∗ list_size_cell p n -∗
    WP call_index api p iv {{ _, list_size_cell p i }}.
  Proof.
    iIntros (Hi) "Hfn Hn".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ _, (a ↦|void*| ∗ b ↦|it_layout i64| ∗ list_size_cell p i)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & Hn)". by iFrame. }
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iPoseProof (read_local a p Ha) as "#Harg".
      iApply (wps_list_number _ _ _ struct_varobject "ob_size" n iv i
        with "Harg Ha Hn"); [by eexists|done|].
      iIntros "Ha Hn". iApply wps_return. iFrame "Hn".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
  Qed.

  (* Obtain provenance from the writable slot itself. No permission is
     needed to inspect the already initialized prefix or unused suffix. *)
  Lemma wps_list_item P e a iv i p base (q : loc) s blocks Φ :
    has_layout_loc a (it_layout i64) -> val_to_Z iv i64 = Some i ->
    reads_ptr P e p -∗ P -∗ a ↦ iv -∗ list_items p base -∗
    (base offset{void*}ₗ i) ↦|void*| -∗
    (P -∗ a ↦ iv -∗ list_items p base -∗ (base offset{void*}ₗ i) ↦ val_of_loc q -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs ((!{PtrOp} (e at{struct_listobject} "ob_item"))
      at_offset{void*, PtrOp, IntOp i64} (use{IntOp i64} (Val a)) <-{PtrOp} Val q; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hi) "#Hread HP Ha Hitems Hslot Hs".
    iAssert (loc_in_bounds (base offset{void*}ₗ i) 0) as "#Hbounds".
    { iDestruct "Hslot" as (v _ _) "Hv". by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    iPoseProof (read_list_items _ _ _ base with "Hread") as "#Harray".
    set v := val_of_loc q. wps_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hi with "Ha"). iIntros "Ha".
    set table := (!{PtrOp} (e at{struct_listobject} "ob_item"))%E. wp_bind. subst table.
    iApply ("Harray" with "[$HP $Hitems]"). iIntros "[HP Hitems]".
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    iIntros (_) "Hslot". by iApply ("Hs" with "HP Ha Hitems Hslot").
  Qed.

  Lemma wp_PyList_SET_ITEM api p base iv i (q : loc) :
    val_to_Z iv i64 = Some i ->
    fntbl_entry api impl_PyList_SET_ITEM -∗ list_items p base -∗
    (base offset{void*}ₗ i) ↦|void*| -∗
    WP Call (Val api) [Val p; Val iv; Val q]
      {{ _, list_items p base ∗ (base offset{void*}ₗ i) ↦ val_of_loc q }}.
  Proof.
    iIntros (Hi) "Hfn Hitems Hslot".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? last ? Hc Hlast]; subst. inversion Hlast; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Hm _]".
      iExists (λ _, (a ↦|void*| ∗ b ↦|it_layout i64| ∗ c ↦|void*| ∗ m ↦|void*| ∗
        list_items p base ∗ (base offset{void*}ₗ i) ↦ val_of_loc q)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & Hc & Hm & H)". by iFrame. }
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iPoseProof (read_local a p Ha) as "#Harg".
      iPoseProof (read_cast with "Harg") as "#Hcast". wps_bind.
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iPoseProof (read_local m p Hm) as "#Hlist".
      iApply (wps_list_item _ _ _ _ _ _ _ _ _ _ _ Hb Hi with "Hlist Hm Hb Hitems Hslot").
      iIntros "Hm Hb Hitems Hslot". iApply wps_return. iFrame "Hitems Hslot".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
      iSplitL "Hc"; [by iApply (forget_pointer with "Hc")|by iApply (forget_pointer with "Hm")].
  Qed.
End ListWrite.
