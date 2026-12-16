From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Slices Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck Payload TruthDispatch
  TupleSliceFrame TupleSliceBounds TupleSliceWhole TupleSliceCopy.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Slice.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).
  Local Notation tuple := TupleSliceCode.struct_tupleobject.

  Definition cut_action e p t n i j Φ :=
    (if cut_whole e t n (cut_lower i) (cut_upper n i j) then
       WP call_ptr (cut_retain e) p {{ Φ }}
     else loc_in_bounds (cut_source p (cut_lower i)) 0 ∗
       ∀ v, ⌜val_to_Z v i64 = Some (cut_upper n i j - cut_lower i)⌝ -∗
          WP call_index (cut_array e) (cut_source p (cut_lower i)) v {{ Φ }})%I.

  (* All normalized bounds, including empty intervals, reach exactly
     one of these two calls. A complete slice of a subclass still copies. *)
  Theorem wp_tupleslice e p t n iv jv i j R Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry (cut_helper e) (tuple_slice_body e) -∗ cut_checks e -∗
    valid_pointer R t -∗ valid_pointer R (cut_class e) -∗
    loc_in_bounds p (ly_size tuple) -∗ object_type p t -∗ var_size p n -∗ R -∗
    (object_type p t -∗ var_size p n -∗ R -∗ cut_action e p t n i j Φ) -∗
    WP slice_expr (cut_helper e) (p,iv,jv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj) "Hfn #Hchecks #Ht #Hcls #Hp Htype Hn HR Hnext".
    iApply (wp_bounds_frame (tuple_slice_body e) "a" "ilow" "ihigh" _ _ _ _ _ _ _
      eq_refl eq_refl eq_refl Hi Hj with "Hfn").
    iIntros (f Hf) "Hcells". iPoseProof "Hchecks" as "[#Hsize _]".
    iApply (wps_cut_bounds _ _ _ _ _ _ _ _ _ Hf Hi Hj with "Hsize Hn Hcells").
    iIntros (lo hi Hlo Hhi) "Hn Hcells".
    iPoseProof (read_cut_whole e f p t lo hi n _ _ R Hf Hlo Hhi
      with "Hchecks Ht Hcls") as "#Hwhole".
    cut_jump. wps_bind. rewrite /AddrOf.
    iApply ("Hwhole" with "[$Hcells $Hn $Htype $HR]").
    iIntros (v Hv) "(Hcells & Hn & Htype & HR)".
    iSpecialize ("Hnext" with "Htype Hn HR").
    rewrite /cut_action. destruct (cut_whole e t n (cut_lower i) (cut_upper n i j)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. cut_jump.
      iDestruct "Hcells" as "(Ha & Hb & Hc)".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local (bf_self f) p (proj1 Hf)) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "HΦ". iApply wps_return.
      by iApply (close_bounds _ _ _ _ _ _ _ _ Hf Hlo Hhi with "[$Ha $Hb $Hc] HΦ").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. cut_jump.
      iDestruct "Hnext" as "[Hsrc Hcall]".
      iApply (wps_cut_copy _ _ _ _ _ _ _ _ Hf Hlo Hhi with "Hp Hsrc Hcells Hcall").
      rewrite /cut_upper /cut_lower. lia.
  Qed.
End Slice.
