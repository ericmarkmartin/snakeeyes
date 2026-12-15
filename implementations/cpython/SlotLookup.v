From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binding Stack Branch TypeInfo.
From SnakeEyes.CPython Require Import TruthOps BufferMethods TypeSlotCode SlotTable SlotFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Lookup.
  Context `{!refinedcG Σ}.

  (* A missing parent suppresses the child read, even for a nested slot.
     Direct slots can hold data pointers as well as code pointers. *)
  Definition slot_tail p (child : Z) target : iProp Σ :=
    (if decide (p = NULL_loc) then ⌜target = None⌝
     else if decide (child = -1) then ⌜pointer_value (val_of_loc p) target⌝
     else ∃ q, slot_word p child q ∗ ⌜pointer_value (val_of_loc q) target⌝)%I.

  Definition slot_path h (row : Z * Z) target :=
    (∃ parent, slot_word h row.1 parent ∗ □ wp_if_precond parent ∗
      slot_tail parent row.2 target)%I.

  Lemma wps_slot_lookup table file bad a b c d h v i row target Φ :
    has_layout_loc a void* -> has_layout_loc b (it_layout i32) -> val_to_Z v i32 = Some i ->
    a ↦ val_of_loc h -∗ b ↦ v -∗ c ↦|void*| -∗ d ↦|it_layout i32| -∗
    slot_record_at table i row -∗ slot_path h row target -∗
    (∀ r, ⌜pointer_value r target⌝ -∗ slot_record_at table i row -∗
      slot_path h row target -∗ Φ r) -∗
    WPs Goto "#9" {{slot_blocks table file bad a b c d, slot_post a b c d Φ}}.
  Proof.
    iIntros (Ha Hb Hv) "Ha Hb Hc Hd [Hfirst Hsub] Hpath Hnext".
    iDestruct "Hpath" as (parent) "(Hword & #Hvalid & Htail)".
    slot_jump. slot_jump. wps_bind.
    iApply (wp_slot_load table a b h v i "slot_offset" row.1 parent _ ltac:(by eexists)
      Ha Hb Hv with "Ha Hb Hfirst Hword").
    iIntros "Ha Hb Hfirst Hword".
    iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
    iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_pointer_null with "Hvalid").
    iAssert (slot_tail parent row.2 target -∗ slot_path h row target)%I with "[Hword]" as "Hpath".
    { iIntros "Htail". iExists parent. by iFrame "Hvalid ∗". }
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    destruct (decide (parent = NULL_loc)) as [Hnull | Hparent].
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. slot_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iFrame "Ha Hb Hc Hd". iEval (rewrite /slot_tail decide_True; last done) in "Htail".
      iDestruct "Htail" as %->.
      iApply ("Hnext" with "[] [$Hfirst $Hsub] [Hpath]"); first by iPureIntro; apply val_to_of_loc.
      iApply "Hpath". by rewrite /slot_tail decide_True.
    - rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. slot_jump. slot_jump.
      wps_bind. iApply wp_left_operand. iApply wp_operand.
      iApply (wp_slot_short table b v i "subslot_offset" row.2 _ ltac:(by eexists)
        Hb Hv with "Hb Hsub"). iIntros (u Hu) "Hb Hsub".
      iApply (wp_integer_cast _ _ row.2 _ _ Hu).
      { have Hrange := val_to_Z_in_range _ _ _ Hu.
        change (-32768 ≤ row.2 ≤ 32767) in Hrange. change (-2147483648 ≤ row.2 ≤ 2147483647). lia. }
      iIntros (k Hk). iApply wp_right_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ row.2 (-1)); [done|done|]. iNext.
      iEval (rewrite /slot_tail decide_False; last done) in "Htail".
      iEval (rewrite /slot_tail decide_False; last done) in "Hpath".
      destruct (decide (row.2 = -1)) as [Hdirect | Hnested].
      + rewrite bool_decide_true; last done.
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. slot_jump.
        wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc". iApply wps_return.
        iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
        iFrame "Ha Hb Hc Hd". iDestruct "Htail" as %Ht.
        by iApply ("Hnext" with "[] [$Hfirst $Hsub] [Hpath]"); last iApply "Hpath".
      + rewrite bool_decide_false; last done.
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. slot_jump. slot_jump.
        iDestruct "Htail" as (q) "[Hq %Hq]".
        wps_bind. iApply (wp_slot_load table c b parent v i "subslot_offset" row.2 q _
          ltac:(by eexists) Hc Hb Hv with "Hc Hb Hsub Hq").
        iIntros "Hc Hb Hsub Hq". iApply wps_return.
        iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
        iFrame "Ha Hb Hc Hd". iApply ("Hnext" with "[] [$Hfirst $Hsub] [Hpath Hq]"); first done.
        iApply "Hpath". iExists q. by iFrame.
  Qed.
End Lookup.
