From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Fields GCLinkFields ReserveCells ReservePop HashCondition
  ListNewCode ListFreelist ListNewPop TupleArrayFrame TuplePoolCode TuplePoolFields TuplePoolFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Pop.
  Context `{!refinedcG Σ}.

  Lemma wps_tuple_pop c f interp j p Φ :
    has_layout_loc (tf_lists f) void* -> has_layout_loc (tf_op f) void* ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    tf_n f ↦|it_layout i64| -∗ tf_lists f ↦ val_of_loc (object_freelists interp) -∗
    number (tf_index f) j -∗ tf_op f ↦ val_of_loc p -∗
    pointer_word (tuple_head interp j) p -∗ tuple_pop c interp j p Φ -∗
    WPs Goto "#4" {{ cache_blocks c f, cache_post f Φ }}.
  Proof.
    iIntros (Ha Hp) "#Hb Hn Ha Hj Hp Hhead (%next & %k & %Hk & #Hobj & Hlink & Hk & Hcall)".
    iAssert (loc_in_bounds (tuple_head interp j) 0) as "#Hhb".
    { iDestruct "Hhead" as "[_ Hm]". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iAssert (loc_in_bounds (tuple_count interp j) 0) as "#Hkb".
    { iDestruct "Hk" as "(_ & %v & _ & Hm)". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iAssert (loc_in_bounds (tuple_start p) 0) as "#Hlb".
    { iDestruct "Hlink" as "[_ Hm]". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iPoseProof (read_tuple_slot _ (tf_index f) _ "items" void* j Ha ltac:(by eexists)
      with "Hb Hhb") as "#Hitems".
    iPoseProof (read_tuple_slot _ (tf_index f) _ "numfree" (it_layout i32) j Ha ltac:(by eexists)
      with "Hb Hkb") as "#Hnum".
    iPoseProof (read_tuple_next _ p Hp with "Hobj Hlb") as "#Hread".
    iPoseProof (read_word _ _ _ next with "Hread") as "#Hword".
    iPoseProof (read_cast with "Hword") as "#Hnext".
    cache_jump. wps_bind. iApply ("Hnext" with "[$Hp $Hlink]"). iIntros "[Hp Hlink]".
    iPoseProof (forget_word with "Hhead") as "Hhead".
    iApply (wps_word with "Hitems [$Ha $Hj] Hhead"). iIntros "Hslot Hhead".
    iApply (wps_decrement_free_count _ _ _ k _ _ _ Hk with "Hnum Hslot Hk").
    iIntros "[Ha Hj] Hk".
    iPoseProof ("Hcall" with "Hhead Hk Hlink") as "Hcall".
    iApply (wps_reserve_callback _ _ _ _ _ _ _ Hp with "Hp Hcall"). iIntros "Hp HΦ".
    wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (number_layout with "Hj") as "Hj". by iFrame.
  Qed.

  Lemma wps_tuple_miss c f interp Φ :
    has_layout_loc (tf_lists f) void* ->
    tf_n f ↦|it_layout i64| -∗ tf_lists f ↦ val_of_loc (object_freelists interp) -∗
    tf_index f ↦|it_layout i64| -∗ tf_op f ↦|void*| -∗ Φ (val_of_loc NULL_loc) -∗
    WPs Goto "#2" {{ cache_blocks c f, cache_post f Φ }}.
  Proof.
    iIntros (Ha) "Hn Ha Hj Hp HΦ". cache_jump. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wps_tuple_bucket c f interp iv n Φ :
    val_to_Z iv i64 = Some n -> 1 ≤ n ≤ 20 ->
    has_layout_loc (tf_n f) (it_layout i64) -> has_layout_loc (tf_lists f) void* ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    tf_n f ↦ iv -∗ tf_lists f ↦ val_of_loc (object_freelists interp) -∗
    tf_index f ↦|it_layout i64| -∗ tf_op f ↦|void*| -∗
    tuple_bucket c interp (n-1) Φ -∗
    WPs Goto "#3" {{ cache_blocks c f, cache_post f Φ }}.
  Proof.
    iIntros (Hiv Hn Hsize Ha) "#Hb Hn Ha Hj Hp (%p & Hhead & Htest & Hpop)".
    cache_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hsize Hiv with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    have Hrange : n - 1 ∈ i64 by change (-9223372036854775808 ≤ n-1 ≤ 9223372036854775807); lia.
    iApply (wp_int_arithop _ _ _ _ n 1 (n-1)); [done|done|done|done|].
    iIntros (u Hu). iNext. have Hval := val_to_of_Z _ _ _ _ Hu.
    iApply (wps_store _ _ _ (IntOp i64) with "Hj"); first exact (val_to_Z_length _ _ _ Hval).
    iIntros (Hj) "Hj".
    iAssert (number (tf_index f) (n-1)) with "[Hj]" as "Hj".
    { iExists u. by iFrame. }
    iPoseProof (forget_int _ _ _ _ Hsize Hiv with "Hn") as "Hn".
    iAssert (loc_in_bounds (tuple_head interp (n-1)) 0) as "#Hhb".
    { iDestruct "Hhead" as "[_ Hm]". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iPoseProof (read_tuple_slot _ (tf_index f) _ "items" void* (n-1) Ha ltac:(by eexists)
      with "Hb Hhb") as "#Hitems".
    iPoseProof (read_word _ _ _ p with "Hitems") as "#Hword".
    wps_bind. iApply ("Hword" with "[Ha Hj Hhead]"); first by iFrame.
    iIntros "([Ha Hj] & Hhead)".
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hp". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_pointer_value_ne _ p _ (val_to_of_loc p) with "Htest").
    destruct (decide (p = NULL_loc)) as [->|Hne].
    - rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      cache_jump. iPoseProof (number_layout with "Hj") as "Hj".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iApply (wps_tuple_miss _ _ _ _ Ha with "Hn Ha Hj Hp"). by iApply "Hpop".
    - rewrite (bool_decide_true (p ≠ NULL_loc)); last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_tuple_pop _ _ _ (n-1) _ _ Ha Hp with "Hb Hn Ha Hj Hp Hhead Hpop").
  Qed.
End Pop.
