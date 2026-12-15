From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack Ssize PointerArray.
From SnakeEyes.CPython Require Import IndexBounds ListInsertFrame ListShiftOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Shift.
  Context `{!refinedcG Σ}.

  Lemma wps_shift_test env e f i j Φ :
    number (ins_i f) i -∗ number (ins_where f) j -∗
    (number (ins_i f) i -∗ number (ins_where f) j -∗
      WPs Goto (if bool_decide (i >= j) then "#6" else "#7") {{ ins_blocks env e f, Φ }}) -∗
    WPs Goto "#5" {{ ins_blocks env e f, Φ }}.
  Proof.
    iIntros "Hi Hj Hnext".
    iDestruct "Hi" as (u [Ha Hu]) "Hi". iDestruct "Hj" as (v [Hb Hv]) "Hj".
    ins_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hu with "Hi"). iIntros "Hi".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hj"). iIntros "Hj".
    iApply (wp_int_ge _ _ _ i j); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (i >= j)); iApply ("Hnext" with "[Hi] [Hj]");
      [iExists u|iExists v|iExists u|iExists v]; by iFrame.
  Qed.

  (* In the live interval [j, j+length suffix), every slot still holds
     its old value. A single gap follows the interval. The backward walk
     moves this gap to j, shifting the suffix by one cell without any
     additional reference-count operations. *)
  Lemma wps_ins_shift env e f base j (suffix : list loc) Φ :
    has_layout_loc (ins_items f) void* -> 0 ≤ j -> j + length suffix ≤ max_int i64 ->
    ins_items f ↦ val_of_loc base -∗ number (ins_where f) j -∗
    number (ins_i f) (j + length suffix - 1) -∗
    pointer_array (base offset{void*}ₗ j) 1 suffix -∗
    (base offset{void*}ₗ (j + length suffix)) ↦|void*| -∗
    (ins_items f ↦ val_of_loc base -∗ number (ins_where f) j -∗ ins_i f ↦|it_layout i64| -∗
      (base offset{void*}ₗ j) ↦|void*| -∗
      pointer_array (base offset{void*}ₗ (j+1)) 1 suffix -∗
      WPs Goto "#7" {{ ins_blocks env e f, Φ }}) -∗
    WPs Goto "#5" {{ ins_blocks env e f, Φ }}.
  Proof.
    intros Ht Hj. induction suffix as [|x suffix IH] using rev_ind.
    - rewrite length_nil Z.add_0_r. iIntros (_) "Ht Hj Hi _ Hgap Hnext".
      iApply (wps_shift_test with "Hi Hj"). iIntros "Hi Hj". rewrite bool_decide_false; last lia.
      iPoseProof (number_layout with "Hi") as "Hi".
      by iApply ("Hnext" with "Ht Hj Hi Hgap []").
    - rewrite length_app Nat2Z.inj_add.
      replace (j + (length suffix + length [x])) with (j + length suffix + 1) by (simpl; lia).
      rewrite Z.add_simpl_r.
      iIntros (Hbound) "Ht Hj Hi Hsuffix Hgap Hnext".
      iApply (wps_shift_test with "Hi Hj"). iIntros "Hi Hj". rewrite bool_decide_true; last lia.
      ins_jump.
      iEval (rewrite pointer_array_app offset_loc_offset_loc) in "Hsuffix".
      iDestruct "Hsuffix" as "(Hsuffix & %Hx & Hx & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hgap") as %Hdst.
      iApply (wps_move_slot _ _ _ _ _ _ _ _ Ht Hx with "Ht Hi Hx Hgap").
      { split; last done. change (-2^63 ≤ j + length suffix + 1). lia. }
      iIntros "Ht Hi Hgap Hx". ins_jump. wps_bind.
      iApply (wp_previous_index _ (j + length suffix) _ ltac:(lia) with "Hi"). iIntros (u Hu) "Hi".
      iPoseProof (number_layout with "Hi") as "Hi".
      iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hi) "Hi".
      iApply (IH ltac:(lia) with "Ht Hj [Hi] Hsuffix Hgap").
      { iExists u. by iFrame. }
      iIntros "Ht Hj Hi Hgap Hsuffix". iApply ("Hnext" with "Ht Hj Hi Hgap [Hsuffix Hx]").
      rewrite pointer_array_app offset_loc_offset_loc.
      replace (j + 1 + length suffix) with (j + length suffix + 1) by lia. by iFrame.
  Qed.
End Shift.
