From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Slices Stack.
From SnakeEyes.CPython Require Import Fields ListSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record slice_env := SliceEnv {
  sl_type : loc; sl_file : loc; sl_bad : loc; sl_get_type : loc; sl_feature : loc;
  sl_assign : loc; sl_locked : loc; sl_copy : loc; sl_is_type : loc; sl_decref : loc;
  sl_size : loc; sl_list_size : loc; sl_tuple_size : loc; sl_sequence : loc;
  sl_message : loc; sl_xdecref : loc; sl_xnew : loc; sl_clear : loc;
  sl_resize : loc; sl_malloc : loc; sl_free : loc; sl_no_memory : loc;
  sl_memcpy : loc; sl_memmove : loc
}.

Definition slice_entry e :=
  impl_PyList_SetSlice (sl_file e) (sl_feature e) (sl_get_type e) (sl_bad e) (sl_assign e).
Definition slice_assign e :=
  impl_list_ass_slice (sl_type e) (sl_list_size e) (sl_decref e) (sl_is_type e)
    (sl_locked e) (sl_copy e).
Definition slice_locked e :=
  impl_list_ass_slice_lock_held (sl_message e) (sl_no_memory e) (sl_list_size e)
    (sl_free e) (sl_malloc e) (sl_sequence e) (sl_tuple_size e) (sl_feature e)
    (sl_size e) (sl_get_type e) (sl_xdecref e) (sl_xnew e) (sl_clear e)
    (sl_resize e) (sl_memcpy e) (sl_memmove e).

Definition slice_call (api : loc) p iv jv :=
  Call (Val api) (Val <$> slice_set_args p iv jv NULL_loc).
Definition slice_formals : list (var_name * layout) :=
  [("a", void*); ("ilow", it_layout i64); ("ihigh", it_layout i64); ("v", void*)].

Record slice_frame := SliceFrame {
  sf_self : loc; sf_low : loc; sf_high : loc; sf_input : loc
}.

Definition slice_blocks fn f (locals : list loc) :=
  subst_stmt (("a", val_of_loc (sf_self f)) :: ("ilow", val_of_loc (sf_low f)) ::
    ("ihigh", val_of_loc (sf_high f)) :: ("v", val_of_loc (sf_input f)) ::
    zip (f_local_vars fn).*1 (val_of_loc <$> locals)) <$> f_code fn.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition slice_layout f :=
    has_layout_loc (sf_self f) void* ∧ has_layout_loc (sf_low f) (it_layout i64) ∧
    has_layout_loc (sf_high f) (it_layout i64) ∧ has_layout_loc (sf_input f) void*.

  Definition slice_args_at f p iv jv :=
    (sf_self f ↦ val_of_loc p ∗ sf_low f ↦ iv ∗ sf_high f ↦ jv ∗
      sf_input f ↦ val_of_loc NULL_loc)%I.

  Definition slice_closed f :=
    (sf_self f ↦|void*| ∗ sf_low f ↦|it_layout i64| ∗ sf_high f ↦|it_layout i64| ∗
      sf_input f ↦|void*|)%I.

  Definition slice_locals fn (locals : list loc) :=
    ([∗ list] l; v ∈ locals; f_local_vars fn, l ↦|v.2|)%I.

  Definition slice_post fn f locals (Φ : val -> iProp Σ) v :=
    (slice_closed f ∗ slice_locals fn locals ∗ Φ v)%I.

  Definition slice_status (Φ : val -> iProp Σ) v :=
    (∃ z, ⌜val_to_Z v i32 = Some z⌝ ∗ Φ v)%I.

  Lemma wp_slice_frame fn api p iv jv i j Φ :
    f_args fn = slice_formals -> f_init fn = "#0" ->
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry api fn -∗
    (∀ f locals, ⌜slice_layout f⌝ -∗ slice_args_at f p iv jv -∗ slice_locals fn locals -∗
      WPs Goto "#0" {{ slice_blocks fn f locals, slice_post fn f locals Φ }}) -∗
    WP slice_call api p iv jv {{ Φ }}.
  Proof.
    iIntros (Hargs Hinit Hi Hj) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) (slice_set_args p iv jv NULL_loc) with "Hapi").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; first exact (val_to_Z_length _ _ _ Hj).
      constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst.
      inversion Hmore as [|d ? last ? Hd Hend]; subst. inversion Hend; subst.
      set f := SliceFrame a b c d.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
      iExists (slice_post fn f locals Φ). iSplitL.
      + by iApply ("Hbody" $! f locals with "[] [$Ha $Hb $Hc $Hd] Hlocals").
      + iIntros (v) "((Ha & Hb & Hc & Hd) & Hlocals & HΦ)".
        rewrite /slice_formals /=. by iFrame.
  Qed.

  Lemma close_slice_args f p iv jv i j :
    slice_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    slice_args_at f p iv jv -∗ slice_closed f.
  Proof.
    iIntros ([Ha [Hb [Hc Hd]]] Hi Hj) "(Ha & Hb & Hc & Hd)".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
    iSplitL "Hc"; first by iApply (forget_int _ _ _ _ Hc Hj with "Hc").
    by iApply (forget_pointer with "Hd").
  Qed.
End Frame.
