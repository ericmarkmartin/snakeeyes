From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary Stack.
From SnakeEyes.CPython Require Import IndexError ListSetCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition setitem_body env msg xdec :=
  impl_PyList_SetItem (idx_error_cell env) msg (idx_list_file env)
    (idx_set_string env) (idx_feature env) (idx_size env) (idx_type env)
    xdec (idx_bad_call env) (idx_valid env).

Record setitem_frame := SetItemFrame {
  si_receiver : loc; si_index : loc; si_value : loc;
  si_self : loc; si_tmp : loc; si_ret : loc
}.

Definition setitem_blocks env msg xdec f :=
  subst_stmt [("op", val_of_loc (si_receiver f)); ("i", val_of_loc (si_index f));
    ("newitem", val_of_loc (si_value f)); ("self", val_of_loc (si_self f));
    ("tmp", val_of_loc (si_tmp f)); ("ret", val_of_loc (si_ret f))]
      <$> f_code (setitem_body env msg xdec).

Ltac setitem_jump :=
  iApply wps_goto;
    [rewrite /setitem_blocks lookup_fmap /setitem_body; cbn [impl_PyList_SetItem f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition setitem_post f (Φ : val -> iProp Σ) v :=
    (si_receiver f ↦|void*| ∗ si_index f ↦|it_layout i64| ∗ si_value f ↦|void*| ∗
     si_self f ↦|void*| ∗ si_tmp f ↦|void*| ∗ si_ret f ↦|it_layout i32| ∗ Φ v)%I.

  Lemma wp_setitem_frame env msg xdec api p iv i q Φ :
    val_to_Z iv i64 = Some i -> fntbl_entry api (setitem_body env msg xdec) -∗
    (∀ f, ⌜has_layout_loc (si_receiver f) void*⌝ -∗ ⌜has_layout_loc (si_index f) (it_layout i64)⌝ -∗
      ⌜has_layout_loc (si_value f) void*⌝ -∗
      si_receiver f ↦ val_of_loc p -∗ si_index f ↦ iv -∗ si_value f ↦ val_of_loc q -∗
      si_self f ↦|void*| -∗ si_tmp f ↦|void*| -∗ si_ret f ↦|it_layout i32| -∗
      WPs Goto "#0" {{ setitem_blocks env msg xdec f, setitem_post f Φ }}) -∗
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
      set f := SetItemFrame a b c s m r. iExists (setitem_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [] [] Ha Hb Hc Hs Hm Hr").
      + iIntros (u) "(Ha & Hb & Hc & Hs & Hm & Hr & HΦ)". by iFrame.
  Qed.

  Lemma wps_setitem_return env msg xdec f v z (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some z ->
    si_receiver f ↦|void*| -∗ si_index f ↦|it_layout i64| -∗ si_value f ↦|void*| -∗
    si_self f ↦|void*| -∗ si_tmp f ↦|void*| -∗ si_ret f ↦|it_layout i32| -∗ Φ v -∗
    WPs (Val (si_ret f) <-{IntOp i32} Val v; Goto "end")
      {{ setitem_blocks env msg xdec f, setitem_post f Φ }}.
  Proof.
    iIntros (Hv) "Ha Hb Hc Hs Hm Hr HΦ".
    iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hr) "Hr". setitem_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr". iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Hr Hv with "Hr") as "Hr".
    rewrite /setitem_post. by iFrame.
  Qed.
End Frame.
