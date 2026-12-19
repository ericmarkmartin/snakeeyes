From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import GCLinks GCObserveBits FinalizerCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition marked_link k := Numeric (Z.lor (link_number k) 1).

Lemma finalized_marked k :
  bit_value IsFinalized (marked_link k) = true.
Proof.
  apply bool_decide_true. intro H.
  have Hbit := f_equal (λ n, Z.testbit n 0) H.
  change (Z.testbit (Z.land (Z.lor (link_number k) 1) 1) 0 = false) in Hbit.
  by rewrite Z.land_spec Z.lor_spec /= Bool.orb_true_r in Hbit.
Qed.

Lemma marked_preserves_high_bits k :
  link_number (marked_link k) ≫ 1 = link_number k ≫ 1.
Proof.
  change (Z.lor (link_number k) 1 ≫ 1 = link_number k ≫ 1).
  rewrite Z.shiftr_lor. change (1 ≫ 1) with 0. by rewrite Z.lor_0_r.
Qed.

Section Mark.
  Context `{!refinedcG Σ}.

  (* The assignment ORs bit zero into the previous link. Keep the
     remaining bits, but make no claim that the integer result can
     subsequently be cast back to a pointer with provenance. *)
  Lemma wp__PyGC_SET_FINALIZED api head p k :
    fntbl_entry api (impl__PyGC_SET_FINALIZED head) -∗ fntbl_entry head impl__Py_AS_GC -∗
    bit_cell IsFinalized p k -∗
    WP call_ptr api p {{ _, bit_cell IsFinalized p (marked_link k) }}.
  Proof.
    iIntros "Hfn Hhead Hcell".
    iAssert (loc_in_bounds (gc_head p) 16) as "#Hb".
    { by iDestruct "Hcell" as "[$ _]". }
    iApply (wp_one_local "op" "gc" with "Hfn"); [done|done|done|].
    iIntros (a b Ha) "Ha Hslot". iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp__Py_AS_GC with "Hhead Hb") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    iIntros (Hslot) "Hslot". wps_bind. iApply wp_left_operand.
    iApply (wp_read_link _ _ PreviousLink _ _ Hslot with "Hslot Hcell").
    iIntros (old [Hold _]) "Hslot Hcell".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (link_number k) 1 (Z.lor (link_number k) 1));
      [done|done|done|done|].
    iIntros (v Hv). iNext.
    have Hnew : link_value (marked_link k) v by split; [by eapply val_to_of_Z|done].
    iApply (wps_write_link _ _ _ _ PreviousLink _ _ _ _ Hslot Hnew with "Hslot Hcell").
    iIntros "Hslot Hcell". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hslot with "Hslot") as "Hslot". by iFrame.
  Qed.
End Mark.
