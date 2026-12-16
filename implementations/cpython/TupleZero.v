From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields Payload ReserveFields ReserveCells Thread ArrayCopy
  TupleSlots TupleArrayFrame TupleNewCode TupleNewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Zero.
  Context `{!refinedcG Σ}.
  Variable a : tuple_array.
  Variable f : tuple_frame.
  Local Notation size := (tn_size f).
  Local Notation index := (tn_index f).
  Local Notation tuple := (tn_tuple f).
  Local Notation blocks := (tuple_new_blocks a f).
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_zero_test j n Φ :
    number index j -∗ number size n -∗
    (number index j -∗ number size n -∗
      WPs Goto (if bool_decide (j < n) then "#4" else "#5") {{ blocks, Φ }}) -∗
    WPs Goto "#3" {{ blocks, Φ }}.
  Proof.
    iIntros "Hj Hn Hnext". iDestruct "Hj" as (v [Hj Hv]) "Hj".
    iDestruct "Hn" as (u [Hn Hu]) "Hn".
    tuple_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hj Hv with "Hj"). iIntros "Hj".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hn Hu with "Hn"). iIntros "Hn".
    iApply (wp_int_lt _ _ _ j n); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (j < n)); iApply ("Hnext" with "[Hj] [Hn]");
      [iExists v|iExists u|iExists v|iExists u]; by iFrame.
  Qed.

  Lemma wps_zero_step p n pre Φ :
    Z.of_nat (length pre) < n -> n ≤ max_int i64 ->
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    pointer_word tuple p -∗ number index (length pre) -∗
    inline_prefix (tuple_start p) (Z.to_nat n) pre -∗
    (pointer_word tuple p -∗ number index (Z.of_nat (length pre) + 1) -∗
      inline_prefix (tuple_start p) (Z.to_nat n) (pre ++ [NULL_loc])%list -∗
      WPs Goto "#3" {{ blocks, Φ }}) -∗
    WPs Goto "#4" {{ blocks, Φ }}.
  Proof.
    iIntros (Hlt Hfit) "#Hp [%Ht Ht] Hi Hdst Hnext".
    iDestruct (inline_destination (tuple_start p) (Z.to_nat n) pre NULL_loc ltac:(lia) with "Hdst") as "[Hgap Hback]".
    iAssert (loc_in_bounds (tuple_start p offset{void*}ₗ length pre) 0) as "#Hslot".
    { iDestruct "Hgap" as (u _ _) "Hu". by iApply (heap_mapsto_loc_in_bounds_0 with "Hu"). }
    iDestruct "Hi" as (iv [Hi Hiv]) "Hi".
    tuple_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hiv with "Hi"). iIntros "Hi".
    iApply wp_right_operand.
    iPoseProof (read_local tuple p Ht) as "#Hlocal".
    iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
      with "Hp Hlocal") as "#Hstart".
    iApply ("Hstart" with "Ht"). iIntros "Ht".
    iApply (wp_ptr_offset with "Hslot"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hgap"); first apply val_of_loc_n_length.
    iIntros "_ Hgap". tuple_new_jump.
    iApply (wps_increment _ _ _ _ _ (max_int i64) _ Hi Hiv ltac:(lia) ltac:(done) with "Hi").
    iIntros (iv' Hiv') "Hi".
    iApply ("Hnext" with "[$Ht] [Hi] (Hback Hgap)"); first done. iExists iv'. by iFrame.
  Qed.

  (* The prefix already consists of initialized cells. Pending cells
     need only a layout, so their old contents may be arbitrary bytes. *)
  Lemma wps_zero_loop p n pre (pending : nat) Φ :
    n ≤ max_int i64 -> n = Z.of_nat (length (pre ++ repeat NULL_loc pending)) ->
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    pointer_word tuple p -∗ number index (length pre) -∗ number size n -∗
    inline_prefix (tuple_start p) (Z.to_nat n) pre -∗
    (pointer_word tuple p -∗ index ↦|it_layout i64| -∗ size ↦|it_layout i64| -∗
      pointer_array (tuple_start p) 1 (pre ++ repeat NULL_loc pending) -∗
      WPs Goto "#5" {{ blocks, Φ }}) -∗
    WPs Goto "#3" {{ blocks, Φ }}.
  Proof.
    intros Hfit. revert pre.
    induction pending as [|pending IH]; intros pre Hlen;
      iIntros "#Hp Ht Hi Hn Hdst Hnext";
      iApply (wps_zero_test with "Hi Hn"); iIntros "Hi Hn".
    - rewrite /= app_nil_r in Hlen. rewrite bool_decide_false; last lia.
      iPoseProof (number_layout with "Hi") as "Hi".
      iPoseProof (number_layout with "Hn") as "Hn".
      iEval (rewrite /= app_nil_r) in "Hnext".
      iEval (rewrite Hlen Nat2Z.id inline_finish) in "Hdst".
      by iApply ("Hnext" with "Ht Hi Hn Hdst").
    - have Hj : Z.of_nat (length pre) < n by rewrite length_app /= in Hlen; lia.
      rewrite bool_decide_true; last done.
      iApply (wps_zero_step _ _ _ _ Hj Hfit with "Hp Ht Hi Hdst").
      iIntros "Ht Hi Hdst".
      have Hnew : n = Z.of_nat (length ((pre ++ [NULL_loc]) ++ repeat NULL_loc pending))
        by rewrite -app_assoc.
      iApply (IH _ Hnew with "Hp Ht [Hi] Hn Hdst [Hnext]").
      + by rewrite length_app /= Nat2Z.inj_add.
      + by rewrite -app_assoc.
  Qed.
End Zero.
