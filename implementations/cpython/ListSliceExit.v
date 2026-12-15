From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Ssize.
From SnakeEyes.CPython Require Import Fields ReserveCells ReferenceWrappers ReleaseCode
  ListSet ListSliceFrame ListSliceBody.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Exit.
  Context `{!refinedcG Σ}.

  Definition slice_null_drop e :=
    (□ WP call_ptr (sl_xdecref e) NULL_loc {{ _, emp }})%I.

  Lemma wp_slice_null_drop e dec :
    fntbl_entry (sl_xdecref e) (impl_Py_XDECREF dec) -∗ slice_null_drop e.
  Proof.
    iIntros "#Hfn !>".
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc NULL_loc) with "Hfn []").
    - iApply wp_if_precond_null.
    - rewrite decide_True; done.
  Qed.

  Lemma close_slice_space e l z :
    val_to_Z (i2v z i32) i32 = Some z ->
    pointer_word (sv_recycle l) (sv_stack l) -∗ sv_fast l ↦|void*| -∗
    sv_vitem l ↦|void*| -∗ sv_value l ↦|void*| -∗ slice_result l z -∗
    slice_counts l -∗ slice_scratch l -∗ locked_space e l.
  Proof.
    iIntros (Hz) "[%Hb Hb] Hfast Hv Hw [%Hr Hr] (Hn & Ho & Hd) (Hit & Hs & Hstack & Htail & Hk)".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hr Hz with "Hr") as "Hr".
    iPoseProof (number_layout with "Hn") as "Hn".
    iPoseProof (number_layout with "Ho") as "Ho".
    iPoseProof (number_layout with "Hd") as "Hd".
    rewrite /locked_space /slice_locals /slice_addresses /=. by iFrame.
  Qed.

  Lemma wp_recycle_test stack :
    stack ↦|mk_array_layout void* 8| -∗
    WP BinOp (NeOp i32) PtrOp PtrOp (Val stack) (Val stack)
      {{ r, ⌜val_to_Z r i32 = Some 0⌝ ∗ stack ↦|mk_array_layout void* 8| }}.
  Proof.
    iIntros "Hstack". iDestruct "Hstack" as (bytes Hlen Hl) "Hbytes".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
    iApply (wp_ptr_relop _ _ _ _ (i2v 0 i32) stack stack false i32 with "Hb Hb");
      [apply val_to_of_loc|apply val_to_of_loc|done| |].
    { rewrite bool_decide_false; first done. by intros H; apply H. }
    iSplit; first by iApply (heap_mapsto_alive with "Hbytes"); rewrite Hlen.
    iSplit; first by iApply (heap_mapsto_alive with "Hbytes"); rewrite Hlen.
    iNext. iSplit; first done. iExists bytes. by iFrame.
  Qed.

  Lemma wps_delete_exit e f l z Φ :
    val_to_Z (i2v z i32) i32 = Some z -> slice_null_drop e -∗
    slice_closed f -∗ slice_saved l -∗ slice_result l z -∗ slice_counts l -∗
    slice_scratch l -∗ Φ (i2v z i32) -∗
    WPs Goto "Error" {{ locked_blocks e f l, locked_post e f l Φ }}.
  Proof.
    iIntros (Hz) "#Hnull Hargs ([%Hb Hb] & [%Hfast Hfast] & Hv & Hw) [%Hr Hr] Hcounts
      (Hit & Hs & Hstack & Htail & Hk) HΦ".
    locked_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wp_right_operand. rewrite /AddrOf. iApply @wp_value.
    iApply (wp_wand with "[Hstack]"); first by iApply (wp_recycle_test with "Hstack").
    iIntros (v) "[%Hv Hstack]". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    locked_jump. locked_jump.
    iApply (wps_drop_local _ _ _ _ _ _ _ Hfast with "Hfast Hnull"). iIntros "Hfast _".
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hr Hz with "Hr"). iIntros "Hr".
    iApply wps_return. iFrame "Hargs". iSplitR "HΦ"; last by iExists z; iFrame.
    by iApply (close_slice_space e l z Hz with "[$Hb] Hfast Hv Hw [$Hr] Hcounts
      [$Hit $Hs $Hstack $Htail $Hk]").
  Qed.

  Lemma wps_delete_clear e f l p iv jv i j Φ :
    slice_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    slice_null_drop e -∗ slice_args_at f p iv jv -∗ slice_saved l -∗
    slice_result l (-1) -∗ slice_counts l -∗ slice_scratch l -∗
    WP call_ptr (sl_clear e) p {{ _, Φ (i2v 0 i32) }} -∗
    WPs Goto "#33" {{ locked_blocks e f l, locked_post e f l Φ }}.
  Proof.
    iIntros (Hlayout Hi Hj) "#Hnull (Ha & Hb & Hc & Hd) (Hbuf & [%Hfast Hfast] & Hv & Hw)
      Hr Hcounts Hscratch Hclear".
    locked_jump. iApply (wps_drop_local _ _ _ _ _ _ _ Hfast with "Hfast Hnull").
    iIntros "Hfast _". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ (proj1 Hlayout) with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hclear"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iSplitL "Ha Hb Hc Hd".
    { by iApply (close_slice_args _ p _ _ _ _ Hlayout Hi Hj with "[$Ha $Hb $Hc $Hd]"). }
    iSplitR "HΦ"; last by iExists 0; iFrame.
    by iApply (close_slice_space e l (-1) ltac:(done) with "Hbuf Hfast Hv Hw Hr Hcounts Hscratch").
  Qed.
End Exit.
