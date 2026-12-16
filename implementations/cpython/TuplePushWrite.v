From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch TypeChecks SetSize
  Payload GCHeader InitVar ObjectDropType SizeWord GCLinkFields ReserveCells ListNewCode
  ListFreelist TupleArrayFrame TuplePoolFields TupleFreeCode TuplePushFrame TuplePushCheck RecursionBudget.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Write.
  Context `{!refinedcG Σ}.

  Definition push_space interp j p next :=
    (loc_in_bounds p (ly_size struct_tupleobject) ∗
     pointer_word (tuple_head interp j) next ∗ tuple_start p ↦|void*|)%I.

  Definition pushed interp j k p next :=
    (pointer_word (tuple_head interp j) p ∗ signed_cell (tuple_count interp j) (k+1) ∗
     pointer_word (tuple_start p) next)%I.

  Lemma wps_push_links (P : iProp Σ) dst head count a interp j k p next s blocks Φ :
    has_layout_loc a void* -> 0 ≤ k < 2000 ->
    reads_ptr (a ↦ val_of_loc p) dst (tuple_start p) -∗
    reads_ptr P head (tuple_head interp j) -∗ reads_ptr P count (tuple_count interp j) -∗
    a ↦ val_of_loc p -∗ P -∗ pointer_word (tuple_head interp j) next -∗
    tuple_start p ↦|void*| -∗ signed_cell (tuple_count interp j) k -∗
    (a ↦ val_of_loc p -∗ P -∗ pushed interp j k p next -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (dst <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} head);
      head <-{PtrOp} use{PtrOp} (Val a);
      count <-{IntOp i32} (use{IntOp i32} count) +{IntOp i32, IntOp i32} (i2v 1 i32);
      s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hp Hk) "#Hlink #Hitems #Hnum Hp Hloc Hhead Hslot Hk Hnext".
    iPoseProof (read_word _ _ _ next with "Hitems") as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    wps_bind. iApply ("Hcast" with "[$Hloc $Hhead]").
    iIntros "[Hloc Hhead]".
    iApply (wps_word with "Hlink Hp Hslot"). iIntros "Hp Hlink'".
    iPoseProof (forget_word with "Hhead") as "Hhead".
    wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wps_word with "Hitems Hloc Hhead"). iIntros "Hloc Hhead".
    have Hfit : k + 1 ∈ i32 by change (-2147483648 ≤ k+1 ≤ 2147483647); lia.
    iApply (wps_adjust_signed _ _ _ k _ (k+1) with "Hnum Hloc Hk"); [done|done|].
    iIntros "Hloc Hk". by iApply ("Hnext" with "Hp Hloc [$Hhead $Hk $Hlink']").
  Qed.

  (* The object is detached. Slot zero becomes a free-list link,
     never a new Python reference to the old head. *)
  Lemma wps_tuple_push e f interp j k p next Φ :
    has_layout_loc (pf_lists f) void* -> has_layout_loc (pf_op f) void* ->
    j < 20 -> 0 ≤ k < 2000 ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    pf_op f ↦ val_of_loc p -∗ push_locals f interp j k -∗ push_space interp j p next -∗
    (pushed interp j k p next -∗ Φ (i2v 1 i32)) -∗
    WPs Goto "#3" {{ push_blocks e f, push_post f Φ }}.
  Proof.
    iIntros (Ha Hp Hj Hk) "#Hb Hp (Ha & Hj & Hk) (#Hobj & Hhead & Hslot) Hnext".
    iEval (rewrite /push_counter decide_True //) in "Hk".
    iAssert (loc_in_bounds (tuple_head interp j) 0) as "#Hhb".
    { iDestruct "Hhead" as "[_ Hm]". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iAssert (loc_in_bounds (tuple_count interp j) 0) as "#Hkb".
    { iDestruct "Hk" as "(_ & %v & _ & Hm)". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iAssert (loc_in_bounds (tuple_start p) 0) as "#Hlb".
    { iDestruct "Hslot" as (v _ _) "Hm". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iPoseProof (read_tuple_slot _ (pf_index f) _ "items" void* j Ha ltac:(by eexists)
      with "Hb Hhb") as "#Hitems".
    iPoseProof (read_tuple_slot _ (pf_index f) _ "numfree" (it_layout i32) j Ha ltac:(by eexists)
      with "Hb Hkb") as "#Hnum".
    iPoseProof (read_tuple_next _ p Hp with "Hobj Hlb") as "#Hlink".
    push_jump. iApply (wps_push_links _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hk
      with "Hlink Hitems Hnum Hp [$Ha $Hj] Hhead Hslot Hk").
    iIntros "Hp [Ha Hj] Hlinks". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (number_layout with "Hj") as "Hj". iFrame "Ha Hp Hj".
    by iApply "Hnext".
  Qed.

  Lemma wps_tuple_rejected e f interp j k p Φ :
    has_layout_loc (pf_lists f) void* -> has_layout_loc (pf_op f) void* ->
    pf_op f ↦ val_of_loc p -∗ push_locals f interp j k -∗
    (push_counter interp j k -∗ Φ (i2v 0 i32)) -∗
    WPs Goto "#4" {{ push_blocks e f, push_post f Φ }}.
  Proof.
    iIntros (Ha Hp) "Hp (Ha & Hj & Hk) Hnext". push_jump. push_jump. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (number_layout with "Hj") as "Hj". iFrame "Ha Hp Hj". by iApply "Hnext".
  Qed.
End Write.
