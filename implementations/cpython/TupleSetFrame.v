From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary Stack.
From SnakeEyes.CPython Require Import IndexError TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_assignment := TupleAssignment {
  ts_index : index_symbols; ts_message : loc; ts_refcnt : loc; ts_xdec : loc
}.

Definition tuple_set_body e :=
  let env := ts_index e in
  impl_PyTuple_SetItem (idx_error_cell env) (ts_message e) (idx_tuple_file env)
    (idx_set_string env) (idx_feature env) (ts_refcnt e) (idx_size env) (idx_type env)
    (ts_xdec e) (idx_bad_call env).

Record tuple_set_frame := TupleSetFrame {
  sf_tuple : loc; sf_index : loc; sf_item : loc;
  sf_old : loc; sf_dst : loc; sf_cell : loc
}.

Definition tuple_set_blocks e f :=
  subst_stmt [("op", val_of_loc (sf_tuple f)); ("i", val_of_loc (sf_index f));
    ("newitem", val_of_loc (sf_item f)); ("_tmp_old_dst", val_of_loc (sf_old f));
    ("_tmp_dst_ptr", val_of_loc (sf_dst f)); ("p", val_of_loc (sf_cell f))]
      <$> f_code (tuple_set_body e).

Ltac tuple_set_jump :=
  iApply wps_goto; [rewrite /tuple_set_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition tuple_set_post f (Φ : val -> iProp Σ) v :=
    (sf_tuple f ↦|void*| ∗ sf_index f ↦|it_layout i64| ∗ sf_item f ↦|void*| ∗
     sf_old f ↦|void*| ∗ sf_dst f ↦|void*| ∗ sf_cell f ↦|void*| ∗ Φ v)%I.

  Lemma wp_tuple_set_frame e api p iv i q Φ :
    val_to_Z iv i64 = Some i -> fntbl_entry api (tuple_set_body e) -∗
    (∀ f, ⌜has_layout_loc (sf_tuple f) void*⌝ -∗ ⌜has_layout_loc (sf_index f) (it_layout i64)⌝ -∗
      ⌜has_layout_loc (sf_item f) void*⌝ -∗
      sf_tuple f ↦ val_of_loc p -∗ sf_index f ↦ iv -∗ sf_item f ↦ val_of_loc q -∗
      sf_old f ↦|void*| -∗ sf_dst f ↦|void*| -∗ sf_cell f ↦|void*| -∗
      WPs Goto "#0" {{ tuple_set_blocks e f, tuple_set_post f Φ }}) -∗
    WP call_three api p iv q {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|s [|m [|r [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? last ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "(Hs & Hm & Hr & _)".
      set f := TupleSetFrame a b c s m r. iExists (tuple_set_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [] [] Ha Hb Hc Hs Hm Hr").
      + iIntros (u) "(Ha & Hb & Hc & Hs & Hm & Hr & HΦ)". by iFrame.
  Qed.

End Frame.
