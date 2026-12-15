From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListWrite
  ListResizeFrame ListSlots ListClearCode ListClearFrame ListShiftOps IndexBounds ListSetWrite ListSliceDelete.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Fixpoint clear_drops e (pending : list loc) (R : iProp Σ) : iProp Σ :=
    match pending with
    | [] => R
    | y :: rest => WP call_ptr (cl_xdecref e) y {{ _, clear_drops e rest R }}
    end%I.

  Lemma wps_clear_test e f i Φ :
    number (cl_i f) i -∗
    (number (cl_i f) i -∗
      WPs Goto (if bool_decide (i >= 0) then "#3" else "#4") {{ clear_blocks e f, Φ }}) -∗
    WPs Goto "#2" {{ clear_blocks e f, Φ }}.
  Proof.
    iIntros "Hi Hnext". iDestruct "Hi" as (v [Hi Hv]) "Hi".
    clear_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hv with "Hi"). iIntros "Hi".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_ge _ _ _ i 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (i >= 0)); iApply ("Hnext" with "[Hi]"); iExists v; by iFrame.
  Qed.

  Lemma wps_clear_item e f base xs cap i y (R : iProp Σ) Φ :
    0 ≤ i -> Indexed.at_index xs i = Some y ->
    pointer_word (cl_items f) base -∗ number (cl_i f) i -∗
    list_slots token base xs cap -∗ WP call_ptr (cl_xdecref e) y {{ _, R }} -∗
    (pointer_word (cl_items f) base -∗ number (cl_i f) (i-1) -∗
      list_slots token base xs cap -∗ R -∗ WPs Goto "#2" {{ clear_blocks e f, Φ }}) -∗
    WPs Goto "#3" {{ clear_blocks e f, Φ }}.
  Proof.
    iIntros (Hi Hindex) "[%Ha Ha] Hi Hslots Hcall Hnext".
    iDestruct (list_slots_replace token _ _ _ _ _ y Hindex with "Hslots")
      as "(%Hl & Hy & Hclose)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hy") as "#B".
    clear_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand.
    set target := ((!{PtrOp} (Val (cl_items f))) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (cl_i f))))%E.
    wp_bind. subst target.
    iApply (wp_slot_address _ _ _ _ _ Ha with "B Ha Hi"). iIntros "Ha Hi".
    iApply (wp_ptr_local _ _ _ Hl with "Hy"). iIntros "Hy".
    iApply (wp_cast_loc _ _ y); first apply val_to_of_loc. iNext.
    iPoseProof ("Hclose" with "Hy") as "Hslots".
    have Hsame : Indexed.replace_at xs i y = xs by apply take_drop_middle, at_index_lookup.
    iEval (rewrite Hsame) in "Hslots".
    iApply (wp_wand with "Hcall"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_previous_index _ i _ Hi with "Hi").
    iIntros (u Hu) "Hi". iPoseProof (number_layout with "Hi") as "Hi".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hl') "Hi".
    iApply ("Hnext" with "[$Ha] [Hi] Hslots HR"); first done. iExists u. by iFrame.
  Qed.

  (* The suffix already released may contain dangling pointer bytes.
     Descending induction reads only a slot of the live prefix. *)
  Lemma wps_clear_loop e f base pending retired cap R Φ :
    pointer_word (cl_items f) base -∗
    number (cl_i f) (Z.of_nat (length pending) - 1) -∗
    list_slots token base (pending ++ retired) cap -∗ clear_drops e (rev pending) R -∗
    (pointer_word (cl_items f) base -∗ cl_i f ↦|it_layout i64| -∗
      list_slots token base (pending ++ retired) cap -∗ R -∗
      WPs Goto "#4" {{ clear_blocks e f, Φ }}) -∗
    WPs Goto "#2" {{ clear_blocks e f, Φ }}.
  Proof.
    revert retired.
    induction pending as [|y pending IH] using rev_ind; intros retired;
      iIntros "Ha Hi Hslots Hcalls Hnext";
      iApply (wps_clear_test with "Hi"); iIntros "Hi".
    - iPoseProof (number_layout with "Hi") as "Hi".
      by iApply ("Hnext" with "Ha Hi Hslots Hcalls").
    - rewrite length_app. cbn [length].
      replace (Z.of_nat (length pending + 1) - 1) with (Z.of_nat (length pending)) by lia.
      rewrite bool_decide_true; last lia.
      iEval (rewrite rev_app_distr /=) in "Hcalls".
      iEval (rewrite -app_assoc /=) in "Hslots Hnext".
      iApply (wps_clear_item _ _ _ _ _ (Z.of_nat (length pending)) _ _ _
        ltac:(lia) (index_on_suffix pending y retired) with "Ha Hi Hslots Hcalls").
      iIntros "Ha Hi Hslots Hcalls".
      by iApply (IH (y :: retired) with "Ha Hi Hslots Hcalls Hnext").
  Qed.
End Loop.
