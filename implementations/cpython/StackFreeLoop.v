From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import ReserveCells ListShiftOps StackFreeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  Fixpoint sf_drops e (xs : list loc) (R : iProp Σ) : iProp Σ :=
    match xs with
    | [] => R
    | y :: rest => WP call_ptr (sf_dec e) y {{ _, sf_drops e rest R }}
    end%I.

  Lemma wps_sf_test l f j len Φ :
    number (sf_i f) j -∗ number (sf_n f) len -∗
    (number (sf_i f) j -∗ number (sf_n f) len -∗
      WPs Goto (if bool_decide (j < len) then "#2" else "#3")
        {{ sf_blocks l f, Φ }}) -∗
    WPs Goto "#1" {{ sf_blocks l f, Φ }}.
  Proof.
    iIntros "Hj Hi Hnext". iDestruct "Hj" as (v [Hj Hv]) "Hj".
    iDestruct "Hi" as (u [Hi Hu]) "Hi".
    sf_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hj Hv with "Hj"). iIntros "Hj".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hi Hu with "Hi"). iIntros "Hi".
    iApply (wp_int_lt _ _ _ j len); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (j < len)); iApply ("Hnext" with "[Hj] [Hi]");
      [iExists v|iExists u|iExists v|iExists u]; by iFrame.
  Qed.

  Lemma wps_sf_item e f array q xs (i : nat) len y (R : iProp Σ) Φ :
    Z.of_nat i < len -> xs !! i = Some y ->
    pointer_word (sf_stack f) array -∗ number (sf_i f) i -∗ number (sf_n f) len -∗
    pointer_array array q xs -∗ WP call_ptr (sf_dec e) y {{ _, R }} -∗
    (pointer_word (sf_stack f) array -∗ number (sf_i f) (i+1) -∗ number (sf_n f) len -∗
      pointer_array array q xs -∗ R -∗ WPs Goto "#1" {{ sf_blocks e f, Φ }}) -∗
    WPs Goto "#2" {{ sf_blocks e f, Φ }}.
  Proof.
    iIntros (Hlt Hindex) "[%Ha Ha] Hi Hn Hxs Hdec Hnext".
    iDestruct "Hn" as (v [Hn Hv]) "Hn".
    iAssert (loc_in_bounds (array offset{void*}ₗ i) 0) as "#Hb".
    { iDestruct (pointer_array_cell _ _ _ _ _ Hindex with "Hxs") as "(_ & Hy & _)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hy"). }
    sf_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand.
    set target := ((!{PtrOp} (Val (sf_stack f))) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (sf_i f))))%E.
    wp_bind. subst target.
    iApply (wp_slot_address _ _ _ _ _ Ha with "Hb Ha Hi"). iIntros "Ha Hi".
    iApply (wp_pointer_array_read _ _ _ _ _ _ Hindex with "Hxs"). iIntros "Hxs".
    iApply (wp_cast_loc _ _ y); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdec"). iIntros (ret) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    sf_jump. iDestruct "Hi" as (u [Hi Hu]) "Hi".
    iApply (wps_increment _ _ _ _ _ _ _ Hi Hu Hlt (val_to_Z_in_range _ _ _ Hv) with "Hi").
    iIntros (z Hz) "Hi". iApply ("Hnext" with "[$Ha] [Hi] [Hn] Hxs HR"); first done.
    - iExists z. by iFrame.
    - iExists v. by iFrame.
  Qed.

  (* The prefix may now contain dangling pointer bytes. Only the live
     suffix is read, once per occurrence and in increasing index order. *)
  Lemma wps_sf_loop e f array q pre pending len R Φ :
    len = Z.of_nat (length (pre ++ pending)) ->
    pointer_word (sf_stack f) array -∗ number (sf_i f) (length pre) -∗ number (sf_n f) len -∗
    pointer_array array q (pre ++ pending) -∗ sf_drops e pending R -∗
    (pointer_word (sf_stack f) array -∗ sf_i f ↦|it_layout i64| -∗ sf_n f ↦|it_layout i64| -∗
      pointer_array array q (pre ++ pending) -∗ R -∗
      WPs Goto "#3" {{ sf_blocks e f, Φ }}) -∗
    WPs Goto "#1" {{ sf_blocks e f, Φ }}.
  Proof.
    revert pre. induction pending as [|y pending IH]; intros pre Hlen;
      iIntros "Ha Hi Hn Hxs Hcalls Hnext";
      iApply (wps_sf_test with "Hi Hn"); iIntros "Hi Hn".
    - rewrite app_nil_r in Hlen. rewrite bool_decide_false; last lia.
      iPoseProof (number_layout with "Hi") as "Hi".
      iPoseProof (number_layout with "Hn") as "Hn".
      by iApply ("Hnext" with "Ha Hi Hn Hxs Hcalls").
    - have Hi : Z.of_nat (length pre) < len by rewrite length_app length_cons in Hlen; lia.
      rewrite bool_decide_true; last done.
      iApply (wps_sf_item _ _ _ _ (pre ++ y :: pending) _ _ y (sf_drops e pending R) _
        Hi ltac:(by rewrite lookup_app_r // Nat.sub_diag) with "Ha Hi Hn Hxs Hcalls").
      iIntros "Ha Hi Hn Hxs Hcalls".
      have Hnew : len = Z.of_nat (length ((pre ++ [y]) ++ pending)) by rewrite -app_assoc.
      iApply (IH _ Hnew with "Ha [Hi] Hn [Hxs] Hcalls [Hnext]").
      + by rewrite length_app /= Nat2Z.inj_add.
      + by rewrite -app_assoc.
      + by rewrite -app_assoc.
  Qed.
End Loop.
