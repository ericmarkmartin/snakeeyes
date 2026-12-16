From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Slices.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck Payload TruthDispatch
  TupleSliceFrame TupleSliceWhole TupleSlice TupleSliceDispatch.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope Z_scope.

Section Entry.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).
  Local Notation tuple := TupleSliceCode.struct_tupleobject.

  Definition slice_entries e api :=
    (fntbl_entry api (get_slice_body e) ∗ slice_gate_entries e ∗
     fntbl_entry (cut_helper e) (tuple_slice_body e) ∗ cut_checks e)%I.

  Lemma wp_tuple_slice e api p t flags n iv jv i j R Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    feature flags (1 ≪ 26) = true ->
    slice_entries e api -∗ valid_pointer R t -∗ valid_pointer R (cut_class e) -∗
    loc_in_bounds p (ly_size tuple) -∗ object_type p t -∗ type_flags t flags -∗
    var_size p n -∗ R -∗
    (object_type p t -∗ type_flags t flags -∗ var_size p n -∗ R -∗
       cut_action e p t n i j Φ) -∗
    WP slice_expr api (p,iv,jv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj Htuple) "(Hfn & Hgate & Hhelper & Hchecks) Ht Hcls #Hp Htype Hflags Hn HR Hnext".
    iDestruct (loc_in_bounds_ptr_in_range with "Hp") as %[Hlo _].
    change (1 ≤ p.2) in Hlo. have Hnz : p ≠ NULL_loc by intros ->; change (1 ≤ 0) in Hlo; lia.
    iApply (wp_PyTuple_GetSlice e api p t flags iv jv i j Φ Hi Hj
      with "Hfn Hgate [Htype Hflags]").
    { rewrite /slice_receiver decide_False //. by iFrame. }
    rewrite /slice_receiver /slice_branch /reject_slice !decide_False // Htuple.
    iIntros "[Htype Hflags]".
    iApply (wp_tupleslice e p t n iv jv i j R Φ Hi Hj
      with "Hhelper Hchecks Ht Hcls Hp Htype Hn HR").
    iIntros "Htype Hn HR". by iApply ("Hnext" with "Htype Hflags Hn HR").
  Qed.
End Entry.
