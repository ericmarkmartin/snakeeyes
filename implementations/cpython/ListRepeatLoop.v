From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListSlots
  ListRepeatSlot ListRepeatFrame ListRepeatCode ListShiftOps ListSetWrite ListSliceDelete.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Fixpoint repeat_adds l (xs : list loc) (n : Z) (R : iProp Σ) : iProp Σ :=
    match xs with
    | [] => R
    | y :: rest => ∀ v, ⌜val_to_Z v i64 = Some (n-1)⌝ -∗
        WP call_index (rl_add l) y v {{ _, repeat_adds l rest n R }}
    end%I.

  Lemma wps_repeat_loop_test l f j len Φ :
    number (rr_index f) j -∗ number (rr_input f) len -∗
    (number (rr_index f) j -∗ number (rr_input f) len -∗
      WPs Goto (if bool_decide (j < len) then "#6" else "#7")
        {{ repetition_blocks l f, Φ }}) -∗
    WPs Goto "#5" {{ repetition_blocks l f, Φ }}.
  Proof.
    iIntros "Hj Hi Hnext". iDestruct "Hj" as (v [Hj Hv]) "Hj".
    iDestruct "Hi" as (u [Hi Hu]) "Hi".
    repetition_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hj Hv with "Hj"). iIntros "Hj".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hi Hu with "Hi"). iIntros "Hi".
    iApply (wp_int_lt _ _ _ j len); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (j < len)); iApply ("Hnext" with "[Hj] [Hi]");
      [iExists v|iExists u|iExists v|iExists u]; by iFrame.
  Qed.

  Lemma wps_repeat_add l f base xs cap j n y (R : iProp Σ) Φ :
    1 < n -> j < max_int i64 -> Indexed.at_index xs j = Some y ->
    pointer_word (rr_items f) base -∗ number (rr_index f) j -∗ number (rr_count f) n -∗
    list_slots token base xs cap -∗
    (∀ v, ⌜val_to_Z v i64 = Some (n-1)⌝ -∗ WP call_index (rl_add l) y v {{ _, R }}) -∗
    (pointer_word (rr_items f) base -∗ number (rr_index f) (j+1) -∗ number (rr_count f) n -∗
      list_slots token base xs cap -∗ R -∗ WPs Goto "#5" {{ repetition_blocks l f, Φ }}) -∗
    WPs Goto "#6" {{ repetition_blocks l f, Φ }}.
  Proof.
    iIntros (Hn Hj Hindex) "[%Ha Ha] Hj Hb Hslots Hcall Hnext".
    iDestruct (list_slots_replace token _ _ _ _ _ y Hindex with "Hslots")
      as "(%Hl & Hy & Hclose)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hy") as "#B".
    repetition_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand.
    set target := ((!{PtrOp} (Val (rr_items f))) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (rr_index f))))%E.
    wp_bind. subst target.
    iApply (wp_slot_address _ _ _ _ _ Ha with "B Ha Hj"). iIntros "Ha Hj".
    iApply (wp_ptr_local _ _ _ Hl with "Hy"). iIntros "Hy".
    iApply (wp_cast_loc _ _ y); first apply val_to_of_loc. iNext.
    iPoseProof ("Hclose" with "Hy") as "Hslots".
    have Hsame : Indexed.replace_at xs j y = xs by apply take_drop_middle, at_index_lookup.
    iEval (rewrite Hsame) in "Hslots".
    iApply (wp_previous_index _ n _ ltac:(lia) with "Hb"). iIntros (v Hv) "Hb".
    iSpecialize ("Hcall" $! v with "[]"); first done.
    iApply (wp_wand with "Hcall"). iIntros (u) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    repetition_jump. iDestruct "Hj" as (iv [Hi Hiv]) "Hj".
    iApply (wps_increment _ _ _ _ _ _ _ Hi Hiv Hj ltac:(done) with "Hj").
    iIntros (iv' Hiv') "Hj".
    iApply ("Hnext" with "[$Ha] [Hj] Hb Hslots HR"); first done. iExists iv'. by iFrame.
  Qed.

  (* Repeated identities, including the receiver itself, are handled
     once per original slot. The new tail remains unread until copying. *)
  Lemma wps_repeat_loop l f base pre pending cap n len R Φ :
    1 < n -> len ≤ max_int i64 -> len = Z.of_nat (length (pre ++ pending)) ->
    pointer_word (rr_items f) base -∗ number (rr_index f) (length pre) -∗
    number (rr_count f) n -∗ number (rr_input f) len -∗
    list_slots token base (pre ++ pending) cap -∗ repeat_adds l pending n R -∗
    (pointer_word (rr_items f) base -∗ rr_index f ↦|it_layout i64| -∗
      number (rr_count f) n -∗ number (rr_input f) len -∗
      list_slots token base (pre ++ pending) cap -∗ R -∗
      WPs Goto "#7" {{ repetition_blocks l f, Φ }}) -∗
    WPs Goto "#5" {{ repetition_blocks l f, Φ }}.
  Proof.
    intros Hn Hfit. revert pre.
    induction pending as [|y pending IH]; intros pre Hlen;
      iIntros "Ha Hj Hb Hi Hslots Hcalls Hnext";
      iApply (wps_repeat_loop_test with "Hj Hi"); iIntros "Hj Hi".
    - rewrite app_nil_r in Hlen. rewrite bool_decide_false; last lia.
      iPoseProof (number_layout with "Hj") as "Hj".
      by iApply ("Hnext" with "Ha Hj Hb Hi Hslots Hcalls").
    - have Hj : Z.of_nat (length pre) < len by rewrite length_app length_cons in Hlen; lia.
      rewrite bool_decide_true; last done.
      iApply (wps_repeat_add _ _ _ _ _ (Z.of_nat (length pre)) _ _ (repeat_adds l pending n R) _
        Hn ltac:(lia) (index_on_suffix pre y pending) with "Ha Hj Hb Hslots Hcalls").
      iIntros "Ha Hj Hb Hslots Hcalls".
      have Hnew : len = Z.of_nat (length ((pre ++ [y]) ++ pending)) by rewrite -app_assoc.
      iApply (IH _ Hnew with "Ha [Hj] Hb Hi [Hslots] Hcalls [Hnext]").
      + by rewrite length_app /= Nat2Z.inj_add.
      + by rewrite -app_assoc.
      + by rewrite -app_assoc.
  Qed.
End Loop.
