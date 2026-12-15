From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Ssize Stack.
From SnakeEyes.CPython Require Import Fields ListCells ListNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Space.
  Context `{!refinedcG Σ}.

  (* A newly allocated header has writable storage. None of these
     fields needs a readable pointer or integer before the first store. *)
  Definition blank_number (p : loc) (sl : struct_layout) name : iProp Σ :=
    (loc_in_bounds p (ly_size sl) ∗ (p at{sl}ₗ name) ↦|it_layout i64|)%I.

  Definition blank_size p := blank_number p struct_varobject "ob_size".
  Definition blank_capacity p := blank_number p struct_listobject "allocated".
  Definition blank_items p : iProp Σ :=
    (loc_in_bounds p (ly_size struct_listobject) ∗
      (p at{struct_listobject}ₗ "ob_item") ↦|void*|)%I.

  Definition blank_list p := (blank_size p ∗ blank_capacity p ∗ blank_items p)%I.

  Lemma wps_init_number P e p sl name v n blocks Φ s :
    is_Some (index_of (sl_members sl) name) -> val_to_Z v i64 = Some n ->
    reads_ptr P e p -∗ P -∗ blank_number p sl name -∗
    (P -∗ list_number p sl name n -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e at{sl} name <-{IntOp i64} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hname Hv) "#Hread HP [#Hp Hn] Hs".
    wps_bind. wp_bind. iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hl) "Hv". iApply ("Hs" with "HP [Hv]"). iFrame "Hp". iExists v. by iFrame.
  Qed.

  Definition list_item_word p v : iProp Σ :=
    (loc_in_bounds p (ly_size struct_listobject) ∗
      ⌜has_layout_loc (p at{struct_listobject}ₗ "ob_item") void*⌝ ∗
      (p at{struct_listobject}ₗ "ob_item") ↦ v)%I.

  (* PyMem_Calloc may return either Caesium representation of NULL.
     Keep the actual bytes until the branch following the store. *)
  Definition list_null_items p :=
    (∃ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ list_item_word p v)%I.

  Lemma wps_init_items P e p v base blocks Φ s :
    val_to_loc v = Some base ->
    reads_ptr P e p -∗ P -∗ blank_items p -∗
    (P -∗ list_item_word p v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e at{struct_listobject} "ob_item" <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hv) "#Hread HP [#Hp Hb] Hs".
    wps_bind. wp_bind. iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hb"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hl) "Hb". iApply ("Hs" with "HP [Hb]"). by iFrame "Hp Hb".
  Qed.

  Lemma wp_init_list_size api p iv i :
    val_to_Z iv i64 = Some i ->
    fntbl_entry api impl_Py_SET_SIZE -∗ blank_size p -∗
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
      iApply (wps_init_number _ _ _ struct_varobject "ob_size" iv i
        with "Harg Ha Hn"); [by eexists|done|].
      iIntros "Ha Hn". iApply wps_return. iFrame "Hn".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
  Qed.
End Space.
