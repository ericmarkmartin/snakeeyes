From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Branch PointerArray.
From SnakeEyes.CPython Require Import Fields ReserveFields IndexError ListReverseOps ListSliceDelta
  TupleArrayFrame TupleSliceFrame TupleSliceBounds.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* The declared inline array has one element, even when the logical
   tuple has none. [pointer_array] covers a longer variable payload. *)
Definition cut_in_range (n : nat) (i : Z) := cut_lower i ≤ Z.max 1 n.
Definition cut_source p i := tuple_start p offset{void*}ₗ i.

Section Copy.
  Context `{!refinedcG Σ}.
  Local Notation tuple := TupleSliceCode.struct_tupleobject.

  Lemma cut_source_bound p q xs i :
    cut_in_range (length xs) i ->
    loc_in_bounds p (ly_size tuple) -∗ pointer_array (tuple_start p) q xs -∗
    loc_in_bounds (cut_source p (cut_lower i)) 0.
  Proof.
    rewrite /cut_in_range /cut_lower /cut_source. iIntros (Hi) "Hp Hxs".
    destruct (decide (Z.max 0 i ≤ 1)) as [Hinline|Hmore].
    - iApply (slice_bound _ 1); first lia.
      iApply (subobject_bound p tuple "ob_item" (mk_array_layout void* 1) with "Hp").
      by eexists.
    - iApply (slice_bound _ (length xs)); first lia.
      iApply (pointer_array_bounds with "Hxs"). intros ->. simpl in Hi. lia.
  Qed.

  (* The endpoint need only be valid for pointer formation. When i = j
     the body still computes the address before passing a zero count. *)
  Lemma wps_cut_copy e f p iv jv i j (Φ : val -> iProp Σ) :
    bounds_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    0 ≤ i ≤ j ->
    loc_in_bounds p (ly_size tuple) -∗ loc_in_bounds (cut_source p i) 0 -∗
    bounds_cells f p iv jv -∗
    (∀ v, ⌜val_to_Z v i64 = Some (j - i)⌝ -∗
      WP call_index (cut_array e) (cut_source p i) v {{ Φ }}) -∗
    WPs Goto "#4" {{ cut_blocks e f, bounds_result f Φ }}.
  Proof.
    iIntros (Hf Hi Hj Hrange) "#Hp #Hsrc (Ha & Hb & Hc) Hnext".
    destruct Hf as [Ha [Hb Hc]].
    have Hdiff : j - i ∈ i64.
    { have H := val_to_Z_in_range _ _ _ Hj.
      change (-2^63 ≤ j ≤ 2^63-1) in H. change (-2^63 ≤ j-i ≤ 2^63-1). lia. }
    cut_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand.
    iPoseProof (read_local (bf_self f) p Ha) as "#Hlocal".
    iPoseProof (read_embedded _ _ _ tuple "ob_item" ltac:(by eexists)
      with "Hp Hlocal") as "#Hstart".
    iApply ("Hstart" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset with "Hsrc"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_slice_difference _ _ _ _ _ _ _ _ Hc Hb Hj Hi eq_refl Hdiff with "Hc Hb").
    iIntros (v Hv) "Hc Hb". iSpecialize ("Hnext" $! v with "[]"); first done.
    iApply (wp_wand with "Hnext"). iIntros (result) "HΦ". iApply wps_return.
    by iApply (close_bounds _ _ _ _ _ _ _ _ ltac:(done) Hi Hj with "[$Ha $Hb $Hc] HΦ").
  Qed.
End Copy.
