From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Slices Stack.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope string_scope.

Record tuple_slice_env := TupleSliceEnv {
  cut_type : loc; cut_feature : loc; cut_file : loc; cut_bad : loc;
  cut_helper : loc; cut_class : loc; cut_exact : loc; cut_size : loc;
  cut_array : loc; cut_retain : loc
}.

Definition get_slice_body e :=
  TupleSliceCode.impl_PyTuple_GetSlice (cut_file e) (cut_feature e) (cut_type e)
    (cut_bad e) (cut_helper e).

Definition tuple_slice_body e :=
  TupleSliceCode.impl_tupleslice (cut_class e) (cut_exact e) (cut_size e)
    (cut_array e) (cut_retain e).

Record bounds_frame := BoundsFrame {
  bf_self : loc; bf_low : loc; bf_high : loc
}.

Definition bounds_blocks fn self low high f :=
  subst_stmt [(self, val_of_loc (bf_self f)); (low, val_of_loc (bf_low f));
    (high, val_of_loc (bf_high f))] <$> f_code fn.

Definition cut_blocks e := bounds_blocks (tuple_slice_body e) "a" "ilow" "ihigh".

Ltac cut_jump :=
  iApply wps_goto; [by rewrite /cut_blocks /bounds_blocks lookup_fmap|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition bounds_layout f :=
    has_layout_loc (bf_self f) void* ∧ has_layout_loc (bf_low f) (it_layout i64) ∧
    has_layout_loc (bf_high f) (it_layout i64).

  Definition bounds_cells f p iv jv :=
    (bf_self f ↦ val_of_loc p ∗ bf_low f ↦ iv ∗ bf_high f ↦ jv)%I.

  Definition bounds_result f (Φ : val -> iProp Σ) v :=
    (bf_self f ↦|void*| ∗ bf_low f ↦|it_layout i64| ∗
     bf_high f ↦|it_layout i64| ∗ Φ v)%I.

  Lemma wp_bounds_frame fn self low high api p iv jv i j Φ :
    f_args fn = [(self, void*); (low, it_layout i64); (high, it_layout i64)] ->
    f_local_vars fn = [] -> f_init fn = "#0" ->
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry api fn -∗
    (∀ f, ⌜bounds_layout f⌝ -∗ bounds_cells f p iv jv -∗
       WPs Goto "#0" {{ bounds_blocks fn self low high f, bounds_result f Φ }}) -∗
    WP slice_expr api (p,iv,jv) {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hi Hj) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) (slice_args p iv jv) with "Hapi").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; [exact (val_to_Z_length _ _ _ Hj)|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst. inversion Hmore; subst.
      set f := BoundsFrame a b c.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (bounds_result f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [$Ha $Hb $Hc]").
      + iIntros (v) "(Ha & Hb & Hc & HΦ)". simpl. by iFrame.
  Qed.

  Lemma close_bounds f p iv jv i j Φ v :
    bounds_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    bounds_cells f p iv jv -∗ Φ v -∗ bounds_result f Φ v.
  Proof.
    iIntros ([Ha [Hb Hc]] Hi Hj) "(Ha & Hb & Hc) HΦ".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
    iSplitL "Hc"; first by iApply (forget_int _ _ _ _ Hc Hj with "Hc").
    done.
  Qed.
End Frame.
