From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Branch TypeInfo.
From SnakeEyes.CPython Require Import TruthOps Probe LongWord IndexBounds TypeSlotCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition slot_limit :=
  UnOp (CastOp (IntOp i32)) (IntOp size_t)
    (BinOp DivOp (IntOp size_t) (IntOp size_t)
      (Val (i2v (mk_array_layout (layout_of struct_PySlot_Offset) 82).(ly_size) size_t))
      (Val (i2v (layout_of struct_PySlot_Offset).(ly_size) size_t))).
Definition slot_invalid i := bool_decide (i ≤ 0) || bool_decide (i >= 82).
Definition slot_guard (b d : loc) :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (LeOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val b))%E (Val (i2v 0 i32)))
    (BinOp (GeOp i32) (IntOp i32) (IntOp i32)
      (use{IntOp i32} (Val b))%E (use{IntOp i32} (Val d))%E).

Lemma slot_valid i : slot_invalid i = false <-> 1 ≤ i ≤ final_slot.
Proof.
  rewrite /slot_invalid /final_slot orb_false_iff !bool_decide_eq_false. lia.
Qed.

Definition slot_blocks table file bad (a b c d : loc) :=
  subst_stmt [("type", val_of_loc a); ("slot", val_of_loc b);
    ("parent_slot", val_of_loc c); ("slots_len", val_of_loc d)] <$>
    f_code (impl_PyType_GetSlot table file bad).

Ltac slot_jump :=
  iApply wps_goto;
    [rewrite /slot_blocks lookup_fmap; cbn [impl_PyType_GetSlot f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Bounds.
  Context `{!refinedcG Σ}.

  Lemma wp_slot_limit (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v i32 = Some 82⌝ -∗ Φ v) -∗ WP slot_limit {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /slot_limit. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 328 4 82); [done|done|done|done|].
    iIntros (u Hu). iNext. iApply (wp_integer_cast _ _ 82); [by eapply val_to_of_Z|done|].
    iIntros (v Hv). by iApply "Hnext".
  Qed.

  Lemma wp_slot_guard b d v u i :
    has_layout_loc b (it_layout i32) -> has_layout_loc d (it_layout i32) ->
    val_to_Z v i32 = Some i -> val_to_Z u i32 = Some 82 ->
    ⊢ reads_flag (b ↦ v ∗ d ↦ u) (slot_guard b d) (slot_invalid i).
  Proof.
    intros Hb Hd Hv Hu. rewrite /slot_guard /slot_invalid. iApply flag_or.
    - iIntros "!>" (Φ) "[Hb Hd] Hnext". iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_int_le _ _ _ i 0); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Hb $Hd]"). by rewrite i2v_bool_Some.
    - iIntros "!>" (Φ) "[Hb Hd] Hnext". iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hd Hu with "Hd"). iIntros "Hd".
      iApply (wp_int_ge _ _ _ i 82); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Hb $Hd]"). by rewrite i2v_bool_Some.
  Qed.

  Definition slot_post a b c d (Φ : val -> iProp Σ) r :=
    (a ↦|void*| ∗ b ↦|it_layout i32| ∗ c ↦|void*| ∗ d ↦|it_layout i32| ∗ Φ r)%I.

  Lemma wp_slot_frame table file bad api h v i Φ :
    val_to_Z v i32 = Some i ->
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    (∀ a b c d, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout i32)⌝ -∗
      a ↦ val_of_loc h -∗ b ↦ v -∗ c ↦|void*| -∗ d ↦|it_layout i32| -∗
      WPs Goto (if slot_invalid i then "#8" else "#9")
        {{ slot_blocks table file bad a b c d, slot_post a b c d Φ }}) -∗
    WP call_index api h v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc h; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|c [|d [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hc & Hd & _)".
      iExists (slot_post a b c d Φ). iSplitL.
      2: { iIntros (r) "(Ha & Hb & Hc & Hd & Hr)". by iFrame. }
      fold (slot_blocks table file bad a b c d).
      slot_jump. wps_bind. iApply wp_slot_limit. iIntros (u Hu).
      iApply (wps_store _ _ _ (IntOp i32) with "Hd"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hd) "Hd". wps_bind.
      iPoseProof (wp_slot_guard _ _ _ _ _ Hb Hd Hv Hu) as "#Hguard".
      iApply ("Hguard" with "[$Hb $Hd]"). iIntros (r Hr) "[Hb Hd]".
      iPoseProof (forget_int _ _ _ _ Hd Hu with "Hd") as "Hd".
      iSpecialize ("Hnext" $! a b c d with "[//] [//] Ha Hb Hc Hd").
      iApply (wps_if _ _ _ _ _ _ _ _ Hr). by destruct (slot_invalid i).
  Qed.
End Bounds.
