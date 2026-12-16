From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import TupleFreeCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_drop := TupleDrop {
  td_runtime : loc;
  td_untrack : loc;
  td_get : loc;
  td_size : loc;
  td_type : loc;
  td_xdec : loc;
  td_deposit : loc;
  td_destroy : loc;
  td_push : loc;
  td_self : loc
}.

Definition drop_body e :=
  impl_tupledealloc (td_runtime e) (td_untrack e) (td_get e) (td_size e)
    (td_type e) (td_xdec e) (td_deposit e) (td_destroy e) (td_push e) (td_self e).

Record drop_frame := DropFrame { df_op : loc; df_index : loc; df_thread : loc }.

Definition drop_subst fn f :=
  subst_stmt [("op", val_of_loc (df_op f)); ("i", val_of_loc (df_index f));
    ("tstate", val_of_loc (df_thread f))] <$> f_code fn.

Definition drop_blocks e := drop_subst (drop_body e).

Ltac drop_jump :=
  iApply wps_goto;
    [rewrite /drop_blocks /drop_subst lookup_fmap /drop_body; cbn [impl_tupledealloc f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition drop_post f (Φ : val -> iProp Σ) v :=
    (df_op f ↦|void*| ∗ df_index f ↦|it_layout i64| ∗ df_thread f ↦|void*| ∗ Φ v)%I.

  Lemma wp_drop_frame_body fn api p Φ :
    f_args fn = [("op", void*)] ->
    f_local_vars fn = [("i", it_layout i64); ("tstate", void*)] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ f, ⌜has_layout_loc (df_op f) void*⌝ -∗
      df_op f ↦ val_of_loc p -∗ df_index f ↦|it_layout i64| -∗ df_thread f ↦|void*| -∗
      WPs Goto "#0" {{ drop_subst fn f, drop_post f Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      set f := DropFrame a b c. iExists (drop_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] Ha Hb Hc").
      + iIntros (v) "(Ha & Hb & Hc & HΦ)". by iFrame.
  Qed.

  Lemma wp_drop_frame e p Φ :
    fntbl_entry (td_self e) (drop_body e) -∗
    (∀ f, ⌜has_layout_loc (df_op f) void*⌝ -∗
      df_op f ↦ val_of_loc p -∗ df_index f ↦|it_layout i64| -∗ df_thread f ↦|void*| -∗
      WPs Goto "#0" {{ drop_blocks e f, drop_post f Φ }}) -∗
    WP call_ptr (td_self e) p {{ Φ }}.
  Proof. by apply wp_drop_frame_body. Qed.
End Drop.
