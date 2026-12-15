From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListWrite
  ListResizeFrame ListSlots ListClearCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record clear_env := ClearEnv {
  cl_impl : loc; cl_set_size : loc; cl_size : loc; cl_xdecref : loc;
  cl_free_items : loc; cl_mem_free : loc
}.

Definition clear_body e :=
  impl_list_clear_impl (cl_set_size e) (cl_size e) (cl_xdecref e) (cl_free_items e).

Record clear_frame := ClearFrame {
  cl_self : loc; cl_resize : loc; cl_i : loc; cl_items : loc; cl_qsbr : loc
}.

Definition clear_blocks e f :=
  subst_stmt [("a", val_of_loc (cl_self f)); ("is_resize", val_of_loc (cl_resize f));
    ("i", val_of_loc (cl_i f)); ("items", val_of_loc (cl_items f));
    ("use_qsbr", val_of_loc (cl_qsbr f))] <$> f_code (clear_body e).

Ltac clear_jump :=
  iApply wps_goto; [rewrite /clear_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition clear_entries e api : iProp Σ :=
    (fntbl_entry api (impl_list_clear (cl_impl e)) ∗
      fntbl_entry (cl_impl e) (clear_body e) ∗
      fntbl_entry (cl_set_size e) impl_Py_SET_SIZE ∗ fntbl_entry (cl_size e) impl_Py_SIZE ∗
      fntbl_entry (cl_free_items e) (impl_free_list_items (cl_mem_free e)))%I.

  Definition clear_post f (R : iProp Σ) (_ : val) : iProp Σ :=
    (cl_self f ↦|void*| ∗ cl_resize f ↦|bool_layout| ∗ cl_i f ↦|it_layout i64| ∗
     cl_items f ↦|void*| ∗ cl_qsbr f ↦|bool_layout| ∗ R)%I.

  Lemma wp_list_clear_call e api p (R : iProp Σ) :
    fntbl_entry api (impl_list_clear (cl_impl e)) -∗
    WP call_index (cl_impl e) p (val_of_bool true) {{ _, R }} -∗
    WP call_ptr api p {{ _, R }}.
  Proof.
    iIntros "Hfn Himpl". iApply (wp_pointer_blocks "a" with "Hfn"); try done.
    iIntros (a Ha) "Ha". iApply wps_goto; first done. iNext.
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_cast_int_bool _ _ 1); first done. iNext.
    iApply (wp_wand with "Himpl"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. iFrame "HR". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_clear_frame e p (R : iProp Σ) :
    fntbl_entry (cl_impl e) (clear_body e) -∗
    (∀ f, ⌜has_layout_loc (cl_self f) void*⌝ -∗ cl_self f ↦ val_of_loc p -∗
      cl_resize f ↦|bool_layout| -∗ cl_i f ↦|it_layout i64| -∗
      cl_items f ↦|void*| -∗ cl_qsbr f ↦|bool_layout| -∗
      WPs Goto "#0" {{ clear_blocks e f, clear_post f R }}) -∗
    WP call_index (cl_impl e) p (val_of_bool true) {{ _, R }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc (cl_impl e)) [val_of_loc p; val_of_bool true] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|it [|q [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hi & Hit & Hq & _)".
      set f := ClearFrame a b i it q. iExists (clear_post f R). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha [Hb] Hi Hit Hq"); first done.
        iExists (val_of_bool true). by iFrame.
      + iIntros (v) "(Ha & Hb & Hi & Hit & Hq & HR)". by iFrame.
  Qed.

  Lemma wp_free_list_items e base (R : iProp Σ) :
    fntbl_entry (cl_free_items e) (impl_free_list_items (cl_mem_free e)) -∗
    WP call_ptr (cl_mem_free e) base {{ _, R }} -∗
    WP call_index (cl_free_items e) base (val_of_bool false) {{ _, R }}.
  Proof.
    iIntros "Hfn Hmem".
    iApply (wp_call (val_of_loc (cl_free_items e)) [val_of_loc base; val_of_bool false] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ _, (a ↦|void*| ∗ b ↦|bool_layout| ∗ R)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & HR)". by iFrame. }
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hmem"). iIntros (v) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha HR".
      iExists (val_of_bool false). by iFrame.
  Qed.
End Frame.
